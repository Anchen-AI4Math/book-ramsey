"""Classify the seven degree-eight vertices and certify each outer completion via SAT."""

import argparse
import itertools
import json
import os
import time
from collections import Counter
from pathlib import Path

from .cadical import native_controls, solve_formula, solver_path
from .cyclic import triangle_score, write_json
from .general import at_most, complete_fixed_edges
from .local_driver import check_pressure, restrict
from .lrat import read_cnf, replay
from .page_cnf import Formula


PAIRS = list(itertools.combinations(range(7), 2))
PERMS = [tuple((*left, *right, 6)) for left in itertools.permutations(range(4))
         for right in itertools.permutations((4, 5))]


def permute(mask, permutation):
    return sum(1 << permutation[i] for i in range(7) if mask >> i & 1)


def layout(low_edges, permutation):
    return tuple(sorted(tuple(sorted((permutation[i], permutation[j]))) for i, j in low_edges))


def low_graphs():
    seen = set()
    for inner in itertools.combinations(itertools.combinations(range(6), 2), 7):
        # Vertex 6 has four low neighbors, renamed 0..3. Other low vertices have three.
        graph = tuple(sorted((*inner, *((v, 6) for v in range(4)))))
        if graph in seen:
            continue
        masks = [sum(1 << y for pair in graph if x in pair for y in pair if y != x)
                 for x in range(7)]
        if [m.bit_count() for m in masks] != [3] * 6 + [4]:
            continue
        if any((masks[i] & masks[j]).bit_count() > 2 for i, j in PAIRS):
            continue
        images = [(layout(graph, p), p) for p in PERMS]
        seen.update(image for image, _ in images)
        stabilizer = [p for image, p in images if image == graph]
        yield graph, masks, stabilizer


def attachments(masks, stabilizer):
    triangles = sorted(sum(1 << u for u in triple) for triple in itertools.combinations(range(7), 3))
    raw = {}
    for x, y in itertools.combinations_with_replacement(triangles, 2):
        residual = [2 - (masks[i] & masks[j]).bit_count()
                    - sum(bool(g & (1 << i) and g & (1 << j)) for g in (x, y)) for i, j in PAIRS]
        if min(residual) < 0 or sum(residual) != 12:
            continue
        groups = [x, y]
        for (i, j), multiplicity in zip(PAIRS, residual):
            groups.extend([(1 << i) | (1 << j)] * multiplicity)
        singles = [8 - masks[i].bit_count() - sum(m >> i & 1 for m in groups) for i in range(7)]
        if min(singles) < 0 or sum(singles) != 4:
            continue
        for i, multiplicity in enumerate(singles):
            groups.extend([1 << i] * multiplicity)
        raw[x, y] = sorted(groups)
    covered = set()
    for (x, y), groups in raw.items():
        if (x, y) in covered:
            continue
        orbit = {tuple(sorted((permute(x, p), permute(y, p)))) for p in stabilizer}
        if not orbit.issubset(raw) or not orbit.isdisjoint(covered):
            raise ValueError("Stabilizer images do not partition the raw attachments")
        covered.update(orbit)
        yield groups, len(orbit)
    if covered != set(raw):
        raise ValueError("An attachment was not represented")


def upper(formula, terms, bound):
    if bound < 0:
        formula.clause()
    else:
        at_most(formula, terms, bound)


def equal(formula, terms, count):
    upper(formula, terms, count)
    upper(formula, [-x for x in terms], len(terms) - count)


def common_bound(formula, edge, sides, fixed):
    """Both outer degrees are 9: red codegree <=2 on red, <=4 on blue."""
    indicators = []
    for first, second in sides:
        variable = formula.variable()
        formula.clause(-first, -second, variable)
        indicators.append(variable)
    upper(formula, indicators + [edge, edge], 4 - fixed)


def case_formula(masks, groups, full):
    n = len(groups)
    pairs = list(itertools.combinations(range(n), 2))
    ids = {edge: i for i, edge in enumerate(pairs, 1)}
    formula = Formula(len(ids))
    def variable(i, j):
        return ids[min(i, j), max(i, j)]
    for z, group in enumerate(groups):
        others = [w for w in range(n) if w != z]
        equal(formula, [variable(z, w) for w in others], 9 - group.bit_count())
        for i in range(7):
            terms = [variable(z, w) for w in others if groups[w] >> i & 1]
            remaining = 3 - (group >> i & 1) - (masks[i] & group).bit_count()
            if i < 6:
                equal(formula, terms, remaining)
            else:
                upper(formula, terms, remaining)
    if full:
        for (z, w), edge in ids.items():
            sides = [(variable(z, t), variable(w, t)) for t in range(n) if t not in (z, w)]
            common_bound(formula, edge, sides, (groups[z] & groups[w]).bit_count())
    return formula, pairs


def controls():
    # Four potential common neighbors and both spine colors, with 0..3 fixed common neighbors.
    checks = 0
    for fixed in range(4):
        formula = Formula(9)
        sides = [(2 + 2*i, 3 + 2*i) for i in range(4)]
        common_bound(formula, 1, sides, fixed)
        for bits in range(1 << 9):
            count = fixed + sum(bool(bits & (1 << (i-1)) and bits & (1 << (j-1))) for i, j in sides)
            if complete_fixed_edges(formula, range(9), bits) != (count <= (2 if bits & 1 else 4)):
                raise ValueError("Outer codegree control failed")
            checks += 1
    return checks


def get_graph(low_edges, groups, pairs, model):
    edges = list(low_edges)
    edges.extend((u, 7 + z) for z, mask in enumerate(groups) for u in range(7) if mask >> u & 1)
    edges.extend((7+i, 7+j) for k, (i, j) in enumerate(pairs, 1) if k in model)
    return {"n": 25, "red_edges": sorted(edges)}


def explore(out, solver):
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise FileExistsError("Choose an empty output directory")
    records = []
    classes = list(low_graphs())
    cells = [(index, edges, masks, groups, weight) for index, (edges, masks, stabilizer) in enumerate(classes)
             for groups, weight in attachments(masks, stabilizer)]
    print(f"Low graphs={len(classes)}, normalized cells={len(cells)}, attachment multisets={sum(c[-1] for c in cells)}", flush=True)
    counts = Counter()
    start = time.monotonic()
    for i, (index, edges, masks, groups, weight) in enumerate(cells):
        check_pressure()
        case = out / f"case-{i:03d}"
        case.mkdir()
        desc = {"case": i, "low_graph_index": index, "low_edges": edges,
                "outside_masks": groups, "triple_orbit_size": weight}
        for full in (False, True):
            stage = "full" if full else "linear"
            formula, pairs = case_formula(masks, groups, full)
            result, model = solve_formula(case / stage, solver, formula, 31007, 50000, 15)
            write_json(case / stage / "result.json", result)
            if result["status"] == "UNSAT" and result.get("certified_unsat"):
                desc.update(status="UNSAT", stage=stage, proof_additions=result["replay"]["lrat_additions"])
                break
            if full:
                if model is not None:
                    graph = get_graph(edges, groups, pairs, model)
                    if triangle_score(graph, 3, 10) != (0, 0):
                        raise ValueError("Alleged full witness fails direct triangle counting")
                    write_json(out / "witness.json", graph)
                desc.update(status=result["status"] if model is not None else "UNKNOWN", stage=stage)
        records.append(desc)
        counts[desc["status"]] += 1
        write_json(out / "cases.json", records)
        if desc["status"] == "SAT":
            break
    summary = {"low_graph_classes": len(classes), "normalized_cases": len(cells),
               "unquotiented_attachment_multisets": sum(c[-1] for c in cells),
               "completed": len(records), "counts": dict(counts),
               "certified_linear": sum(d["status"] == "UNSAT" and d["stage"] == "linear" for d in records),
               "proof_additions": sum(d.get("proof_additions", 0) for d in records),
               "all_excluded": counts["UNSAT"] == len(cells) and len(cells) > 0,
               "elapsed_seconds": round(time.monotonic()-start, 3)}
    write_json(out / "summary.json", summary)
    return summary


def audit_directory(out):
    records = json.loads((out / "cases.json").read_bytes())
    cells = [(edges, masks, groups, weight) for edges, masks, stabilizer in low_graphs()
             for groups, weight in attachments(masks, stabilizer)]
    if len(records) != len(cells):
        raise ValueError("Incomplete case manifest")
    additions = 0
    for i, (rec, (edges, masks, groups, weight)) in enumerate(zip(records, cells)):
        if (rec["case"] != i or rec["stage"] not in ("linear", "full") or
                rec["low_edges"] != [list(e) for e in edges] or rec["outside_masks"] != groups or
                rec["triple_orbit_size"] != weight or rec["status"] != "UNSAT"):
            raise ValueError("Incorrect case or unsettled status")
        folder = out / f"case-{rec['case']:03d}" / rec["stage"]
        formula, _ = case_formula(masks, groups, rec["stage"] == "full")
        variables, clauses = read_cnf(folder / "general.cnf")
        if variables != formula.variables or clauses[1:] != formula.clauses:
            raise ValueError("Stored CNF differs from the specified outer completion")
        additions += replay(folder / "general.cnf", folder / "trace.lrat")["lrat_additions"]
    return {"certified_cells": len(cells), "lrat_additions": additions}


def run():
    solver = solver_path()
    print("Native controls", native_controls(solver), "outer-codegree checks", controls(), flush=True)
    out = Path.home() / ".local/share/openresearch/files/book-ramsey/seven-low-sat" / os.environ["ORX_RUN_ID"]
    print('::orx:: {"phase":"outer","step":0,"of":1}', flush=True)
    result = explore(out, solver)
    if result["all_excluded"]:
        result["full_manifest_replay"] = audit_directory(out)
        write_json(out / "summary.json", result)
    print("Seven-low SAT:", json.dumps(result, sort_keys=True), flush=True)
    print("::orx:: " + json.dumps({"phase": "outer", "step": 1, "of": 1, "m": {
        "cases": result["normalized_cases"], "excluded": result["counts"].get("UNSAT", 0),
        "unknown": result["counts"].get("UNKNOWN", 0), "found_witness": result["counts"].get("SAT", 0)}}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--out", type=Path)
    action.add_argument("--audit", type=Path)
    action.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    print("Limits", restrict(memory_mib=512, minimum_mib=192), flush=True)
    if args.self_test:
        print("Verified outer-codegree cases", controls())
    elif args.audit:
        print(audit_directory(args.audit))
    else:
        print(explore(args.out, solver_path()))
