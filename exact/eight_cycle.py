"""Enumerate the 112-red-edge subcase with exactly two exterior triples of type {0,2,5}."""

import argparse
import itertools
import json
import os
import time
from collections import Counter
from pathlib import Path

from .cadical import native_controls, solve_formula, solver_path
from .cyclic import triangle_score, write_json
from .local_driver import check_pressure, restrict
from .lrat import replay
from .page_cnf import Formula
from .seven import common_bound, equal, upper


def mask(vertices):
    return sum(1 << v for v in vertices)


V = tuple(range(8))
H = [mask(((v - 1) % 8, (v + 1) % 8)) for v in V]
PAIRS = tuple(itertools.combinations(V, 2))
TRIPLES = tuple(mask(t) for t in itertools.combinations(V, 3))
DIHEDRAL = tuple(tuple((a + step * v) % 8 for v in V) for a in V for step in (-1, 1))
IMAGES = tuple({g: mask(p[u] for u in V if g >> u & 1) for g in TRIPLES} for p in DIHEDRAL)
KIND = {g: min(image[g] for image in IMAGES) for g in TRIPLES}
GROUPS = {t: tuple(g for g in TRIPLES if KIND[g] == t) for t in (7, 11, 19, 21, 37)}
PARTS = [tuple(range(i, 8, 2)) for i in range(2)]
PAIR_CAP = {(a, b): 3 - 2 * int(bool(H[a] & (1 << b))) - (H[a] & H[b]).bit_count()
            for a, b in PAIRS}
PAIR_MASKS = {pair: mask(pair) for pair in PAIRS}
T = tuple(range(16))
TPAIRS = tuple(itertools.combinations(T, 2))


def degree_counts(groups):
    return [sum(g >> u & 1 for g in groups) for u in V]


def parity_completion(used):
    """The four triples within either parity class are indexed by their omitted vertex."""
    added = []
    for part in PARTS:
        residual = [6 - used[v] for v in part]
        number, remainder = divmod(sum(residual), 3)
        if remainder or min(residual) < 0 or max(residual) > number:
            return None
        for v, r in zip(part, residual):
            added.extend([mask(u for u in part if u != v)] * (number - r))
    return added


def classify():
    if [len(GROUPS[t]) for t in GROUPS] != [8, 16, 16, 8, 8] or len(KIND) != 56:
        raise ValueError("Incorrect triple orbit partition")
    edges = [mask((i, (i+1) % 8)) for i in V]
    choices = {kind: [tuple(g for g in GROUPS[kind] if g & e == e) for e in edges]
               for kind in (11, 19)}
    if any(len(v) != 2 for rows in choices.values() for v in rows):
        raise ValueError("Every cycle edge must have two choices for each mixed type")
    anchors = [(pair, degree_counts(pair)) for pair in itertools.combinations_with_replacement(GROUPS[37], 2)]
    raw = set()
    trials = 0
    parity_valid = 0
    for type_b in itertools.combinations(V, 2):
        check_pressure()
        options = [choices[11 if i in type_b else 19][i] for i in V]
        for edge_groups in itertools.product(*options):
            initial = degree_counts(edge_groups)
            for special, increments in anchors:
                trials += 1
                extra = parity_completion([a+b for a, b in zip(initial, increments)])
                if extra is None:
                    continue
                parity_valid += 1
                groups = tuple(sorted((*edge_groups, *special, *extra)))
                if any(sum(g & pair_mask == pair_mask for g in groups) > PAIR_CAP[pair]
                       for pair, pair_mask in PAIR_MASKS.items()):
                    continue
                if len(extra) != 6 or degree_counts(groups) != [6]*8 or groups in raw:
                    raise ValueError("Incorrect degree completion or duplicated raw construction")
                raw.add(groups)
    if trials != 258048:
        raise ValueError("Incomplete enumeration of the mixed triples")
    covered = set()
    representatives = []
    for groups in sorted(raw):
        if groups in covered:
            continue
        orbit = {tuple(sorted(image[g] for g in groups)) for image in IMAGES}
        if not orbit <= raw or not orbit.isdisjoint(covered):
            raise ValueError("Dihedral orbits do not partition the raw designs")
        covered.update(orbit)
        representatives.append({"masks": list(groups), "orbit_size": len(orbit)})
    if raw != covered:
        raise ValueError("Incomplete orbit coverage")
    return {"mixed_constructions": trials, "parity_completions": parity_valid,
            "labelled_designs": len(raw), "representatives": representatives}


def row_domains(groups):
    by_vertex = [mask(i for i, g in enumerate(groups) if g >> s & 1) for s in V]
    domain = []
    for i, g in enumerate(groups):
        caps = [4 - 2 * (g >> s & 1) - (H[s] & g).bit_count() for s in V]
        eligible = [j for j in T if j != i and (g & groups[j]).bit_count() <= 2]
        allowed = []
        for neighbors in itertools.combinations(eligible, 6):
            row = mask(neighbors)
            if all((row & col).bit_count() <= cap for col, cap in zip(by_vertex, caps)):
                allowed.append(row)
        if not allowed:
            return i, []
        domain.append(allowed)
    return None, domain


def outer_formula(groups, domain):
    ids = {pair: j for j, pair in enumerate(TPAIRS, 1)}
    formula = Formula(len(TPAIRS))
    def edge(i, j):
        return ids[min(i, j), max(i, j)]
    for i, g in enumerate(groups):
        other = [j for j in T if i != j]
        equal(formula, [edge(i,j) for j in other], 6)
        for s in V:
            terms = [edge(i,j) for j in other if groups[j] >> s & 1]
            upper(formula, terms, 4 - 2 * (g >> s & 1) - (g & H[s]).bit_count())
        if len(domain[i]) <= 80:
            selectors = []
            for row in domain[i]:
                literal = formula.variable()
                selectors.append(literal)
                for j in other:
                    formula.clause(-literal, edge(i,j) if row >> j & 1 else -edge(i,j))
            formula.clause(*selectors)
    for (i,j), var in ids.items():
        sides = [(edge(i,k), edge(j,k)) for k in T if k not in (i,j)]
        common_bound(formula, var, sides, (groups[i] & groups[j]).bit_count())
    return formula


def reconstruct(groups, values):
    red = [(0,1+s) for s in V]
    red.extend(tuple(sorted((1+s,1+(s+1)%8))) for s in V)
    red.extend((1+s,9+i) for i, g in enumerate(groups) for s in V if g >> s & 1)
    red.extend((9+i,9+j) for k,(i,j) in enumerate(TPAIRS, 1) if k in values)
    graph = {"n":25, "red_edges":sorted(red)}
    if len(red) != 112 or triangle_score(graph,3,10) != (0,0):
        raise ValueError("Alleged 112-edge witness fails independent triangle recount")
    return graph


def verify(out):
    classes = classify()
    if classes != json.loads((out / "attachments.json").read_bytes()):
        raise ValueError("Regenerated attachment list differs")
    records = json.loads((out / "completions.json").read_bytes())
    if len(records) != len(classes["representatives"]):
        raise ValueError("Incomplete list of completions")
    from .lrat import read_cnf
    proof_rows = 0
    for i, (representative, record) in enumerate(zip(classes["representatives"], records)):
        groups = representative["masks"]
        if record["case"] != i:
            raise ValueError("Manifest order mismatch")
        if record["status"] in ("empty_row", "UNSAT"):
            empty, domain = row_domains(groups)
            if record["status"] == "empty_row":
                if record["outer_vertex"] != empty:
                    raise ValueError("Empty-domain certificate failed")
                continue
            folder = out / f"case-{i:04d}"
            formula = outer_formula(groups, domain)
            n, clauses = read_cnf(folder / "general.cnf")
            if n != formula.variables or clauses[1:] != formula.clauses:
                raise ValueError("Stored formula differs from regenerated constraints")
            steps = replay(folder / "general.cnf", folder / "trace.lrat")["lrat_additions"]
            if steps != record["proof_additions"]:
                raise ValueError("LRAT step count disagrees")
            proof_rows += steps
        elif record["status"] == "SAT":
            graph = json.loads((out / "witness.json").read_bytes())
            if triangle_score(graph,3,10) != (0,0):
                raise ValueError("Invalid saved witness")
    return {"verified_designs":len(records), "replayed_lrat_additions":proof_rows}


def explore(out):
    out.mkdir(parents=True, exist_ok=False)
    classes = classify()
    write_json(out / "attachments.json", classes)
    reps = classes["representatives"]
    print("Attachment coverage", {k:v for k,v in classes.items() if k != "representatives"},
          "orbits",len(reps), flush=True)
    solver = solver_path()
    records = []
    deadline = time.monotonic() + 150
    found = False
    for i, representative in enumerate(reps):
        check_pressure()
        rec = {"case":i}
        groups = representative["masks"]
        if found or time.monotonic() >= deadline:
            rec["status"] = "unprocessed"
        else:
            empty, domain = row_domains(groups)
            if empty is not None:
                rec.update(status="empty_row", outer_vertex=empty)
            else:
                case = out / f"case-{i:04d}"
                result, model = solve_formula(case, solver, outer_formula(groups, domain),
                                              25112, 50000, min(12, max(0.5, deadline-time.monotonic())))
                write_json(case / "result.json", result)
                if model is not None:
                    write_json(out / "witness.json", reconstruct(groups, model))
                    rec["status"] = "SAT"
                    found = True
                elif result.get("certified_unsat"):
                    rec.update(status="UNSAT", proof_additions=result["replay"]["lrat_additions"])
                else:
                    rec["status"] = "UNKNOWN"
        records.append(rec)
    write_json(out / "completions.json", records)
    counts = Counter(r["status"] for r in records)
    excluded = counts["empty_row"] + counts["UNSAT"]
    summary = {"mixed_constructions":classes["mixed_constructions"],
               "parity_completions":classes["parity_completions"], "raw":classes["labelled_designs"],
               "cases":len(reps), "excluded":excluded, "unknown":counts["unprocessed"]+counts["UNKNOWN"],
               "found_witness":int(found), "counts":dict(counts),
               "fully_excluded":excluded == len(reps), "proof_additions":sum(r.get("proof_additions",0) for r in records)}
    write_json(out / "summary.json", summary)
    return summary


def run():
    print("SAT controls", native_controls(solver_path()), flush=True)
    print('::orx:: {"phase":"outer","step":0,"of":1}', flush=True)
    out = Path.home() / ".local/share/openresearch/files/book-ramsey/eight-cycle" / os.environ["ORX_RUN_ID"]
    result = explore(out)
    print("Eight-cycle | E=2 |", json.dumps(result, sort_keys=True), flush=True)
    metrics = {k: result[k] for k in ("mixed_constructions","raw","cases","excluded","unknown","found_witness")}
    print("::orx:: " + json.dumps({"phase":"outer", "step":1, "of":1, "m":metrics}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=Path, required=True)
    args = parser.parse_args()
    print(restrict(memory_mib=512, minimum_mib=192), flush=True)
    print(verify(args.audit))
