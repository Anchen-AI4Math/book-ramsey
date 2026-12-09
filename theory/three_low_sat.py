"""Complete the six assigned 111-red-edge attachment classes with SAT and LRAT."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from exact.general import at_most, complete_fixed_edges, edge_id, lex_ge
from exact.local_driver import RESERVE, free_bytes, restrict
from exact.lrat import replay
from exact.page_cnf import Formula
from theory.path_two_cycles import centered_path_permutations, representatives
from theory.three_low_designs import PAIRS, attachments, low_neighbors, row_domains
from verifier import evaluate


SPEC = Path(__file__).with_name("three-low-cases.json")
SEED = 310111
CONFLICTS = 150_000
SECONDS = 25
PROOF_LIMIT = 32 << 20
PEER_CASE = (4, 6, 6, 0, 6, 0, 0, 0)
SCHEDULED_CASE = 2
SCHEDULED_SUBCASES = (7, 8)


def bound(formula, literals, maximum, condition=None):
    if maximum >= len(literals):
        return
    if maximum < 0:
        formula.clause(*(() if condition is None else (-condition,)))
        return
    first = len(formula.clauses)
    at_most(formula, literals, maximum)
    if condition is not None:
        for index in range(first, len(formula.clauses)):
            formula.clauses[index] += (-condition,)


def interval(formula, literals, minimum, maximum):
    bound(formula, literals, maximum)
    bound(formula, [-lit for lit in literals], len(literals) - minimum)


def instance(rows, columns, degrees, red_pages, blue_pages, *,
             exact_red=(), exact_blue=(), symmetry=True, low_slack=False):
    """Fix all low-low and low-high edges; encode only high-high colors."""
    a = len(rows)
    size = a + len(columns)
    high = range(a, size)
    edges = list(combinations(high, 2))
    ids = {edge: index for index, edge in enumerate(edges, 1)}
    formula = Formula(len(edges))

    def edge(u, v):
        return edge_id(ids, u, v)

    def blue_codegree(u, v):
        return blue_pages + degrees[u] + degrees[v] - (size - 2)

    slack = [0] * a
    if low_slack:
        for u in range(a):
            # Sum of pairwise upper bounds minus the fixed sum of actual
            # codegrees. Low-low deficits are subtracted separately below.
            neighbors = [v for v in range(a) if (rows[u] >> v) & 1]
            neighbors.extend(v for v, col in zip(high, columns) if (col >> u) & 1)
            slack[u] = sum(red_pages if v in neighbors else blue_codegree(u, v)
                           for v in range(size) if v != u)
            slack[u] -= sum(degrees[v] - 1 for v in neighbors)

    for u, v in combinations(range(a), 2):
        red = (rows[u] >> v) & 1
        limit = red_pages if red else blue_codegree(u, v)
        common = (rows[u] & rows[v]).bit_count()
        common += sum(bool(col & (1 << u)) and bool(col & (1 << v)) for col in columns)
        if common > limit:
            formula.clause()
        if low_slack:
            slack[u] -= limit - common
            slack[v] -= limit - common

    for z, col in zip(high, columns):
        degree = degrees[z] - col.bit_count()
        interval(formula, [edge(z, w) for w in high if w != z], degree, degree)
        for u, adjacency in enumerate(rows):
            red = (col >> u) & 1
            fixed = (col & adjacency).bit_count()
            limit = (red_pages if red else blue_codegree(u, z)) - fixed
            values = [edge(z, w) for w, alt in zip(high, columns) if w != z and alt & (1 << u)]
            exact = u in (exact_red if red else exact_blue)
            lower = limit if exact else max(0, limit - slack[u]) if low_slack else 0
            interval(formula, values, lower, limit)

    for u, v in edges:
        fixed = (columns[u - a] & columns[v - a]).bit_count()
        common = []
        for w in high:
            if w in (u, v):
                continue
            x, y = edge(u, w), edge(v, w)
            red_common = formula.variable()
            formula.clause(-x, -y, red_common)
            formula.clause(-red_common, x)
            formula.clause(-red_common, y)
            common.append(red_common)
        red_limit = red_pages - fixed
        blue_limit = blue_codegree(u, v) - fixed
        bound(formula, common, max(red_limit, blue_limit))
        if red_limit < blue_limit:
            bound(formula, common, red_limit, edge(u, v))
        elif blue_limit < red_limit:
            bound(formula, common, blue_limit, -edge(u, v))
        if symmetry and columns[u - a] == columns[v - a] and degrees[u] == degrees[v]:
            lex_ge(formula, [(edge(u, w), edge(v, w)) for w in high if w not in (u, v)])
    return formula, edges


def read_cases():
    supplied = json.loads(SPEC.read_text(encoding="utf-8"))["cases"]
    expected = {(name, counts) for name, low in (("P3", ((0, 1), (1, 2))), ("C3", PAIRS))
                for counts in attachments(low)}
    found = {(case["low_graph"], tuple(case["attachment_counts"])) for case in supplied}
    if len(supplied) != 7 or found != expected:
        raise ValueError("The case list does not cover all seven classes")
    selected = []
    for index, row in enumerate(supplied, 1):
        counts = tuple(row["attachment_counts"])
        columns = [mask for mask, count in enumerate(counts) for _ in range(count)]
        low = tuple(map(tuple, row["low_red_edges"]))
        known_low = ((0, 1), (1, 2)) if row["low_graph"] == "P3" else PAIRS
        if low != known_low or len(columns) != 22 or columns != row["exterior_masks"]:
            raise ValueError(f"Case {index} has inconsistent fixed colors")
        masks = low_neighbors(low)
        if any(masks[u].bit_count() + sum(bool(c & (1 << u)) for c in columns) != 8
               for u in range(3)):
            raise ValueError(f"Case {index} does not have three fixed red degrees of eight")
        domains = row_domains(low, counts)
        if any(domains[key] != row[key] for key in ("exact_red", "exact_blue")):
            raise ValueError(f"Case {index} equality rules were altered")
        if counts != PEER_CASE:
            selected.append(dict(row, index=index))
    if len(selected) != 6:
        raise ValueError("The peer case must be the only omitted class")
    return selected


def path_constraints(formula, edges, columns):
    """Add the path endpoints' saturated codegrees in disjoint groups."""
    ids = {edge: index for index, edge in enumerate(edges, 1)}
    masks = dict(enumerate(columns, 3))
    t, = (z for z, mask in masks.items() if mask & 5 == 5)
    x = [z for z, mask in masks.items() if mask & 5 == 1]
    y = [z for z, mask in masks.items() if mask & 5 == 4]
    z_group = [z for z, mask in masks.items() if mask & 5 == 0]
    b = (masks[t] >> 1) & 1

    for u, mask in masks.items():
        to_x = [edge_id(ids, u, v) for v in x if v != u]
        to_y = [edge_id(ids, u, v) for v in y if v != u]
        to_z = [edge_id(ids, u, v) for v in z_group if v != u]
        if u == t:
            targets = (2 - b, 2 - b, 3 + b)
        else:
            a, m, c = (mask >> bit & 1 for bit in range(3))
            to_t = edge_id(ids, u, t)
            to_x.append(to_t)
            to_y.append(to_t)
            to_z.append(-to_t)
            targets = (3 - a - m, 3 - c - m, 4 + m)
        for literals, target in zip((to_x, to_y, to_z), targets):
            interval(formula, literals, target, target)

    midpoint = [edge_id(ids, t, u) for u, mask in masks.items() if u != t and mask & 2]
    bound(formula, midpoint, 1 - b)


def forbid_path_cliques(formula, edges, rows, columns):
    """A red K4 would need all three low vertices, which induce a path."""
    ids = {edge: index for index, edge in enumerate(edges, 1)}
    for vertices in combinations(range(3 + len(columns)), 4):
        literals = []
        for u, v in combinations(vertices, 2):
            if u >= 3:
                literals.append(-ids[u, v])
                continue
            known_red = (rows[u] >> v) & 1 if v < 3 else (columns[v - 3] >> u) & 1
            if not known_red:
                break
        else:
            formula.clause(*literals)


def case_instance(case, *, forbid_k4=False, split=None, path_symmetry=False):
    columns = case["exterior_masks"]
    rows = low_neighbors(tuple(map(tuple, case["low_red_edges"])))
    formula, edges = instance(rows, columns, [8] * 3 + [9] * 22, 2, 9,
                              exact_red=case["exact_red"], exact_blue=case["exact_blue"],
                              low_slack=True, symmetry=split is None)
    if case["low_graph"] == "P3":
        path_constraints(formula, edges, columns)
    if forbid_k4:
        if case["low_graph"] != "P3":
            raise ValueError("The red K4 exclusion requires a low-degree path")
        forbid_path_cliques(formula, edges, rows, columns)
    if split is not None:
        ids = {edge: index for index, edge in enumerate(edges, 1)}
        fixed = {(u, v): red for u, v, red in split["fixed_edges"]}
        units = [ids[edge] if fixed[edge] else -ids[edge] for edge in edges if edge in fixed]
        if len(units) != 51 or units != split["dimacs_units"]:
            raise ValueError("The fixed colors and DIMACS units do not agree")
        for unit in units:
            formula.clause(unit)
        t = split["t"]
        z_group = [u for u, mask in enumerate(columns, 3) if mask in (0, 2)]
        types = {u: (columns[u - 3], fixed[min(u, t), max(u, t)]) for u in z_group}
        for u, v in combinations(z_group, 2):
            if types[u] == types[v]:
                lex_ge(formula, [(edge_id(ids, u, w), edge_id(ids, v, w))
                                 for w in range(3, 25) if w not in (u, v)])
        if path_symmetry:
            for permutation in centered_path_permutations(case, split):
                comparison = []
                for u, v in edges:
                    original = ids[u, v]
                    permuted = edge_id(ids, permutation[u], permutation[v])
                    if (u, v) not in fixed and original != permuted:
                        comparison.append((original, permuted))
                lex_ge(formula, comparison)
    return formula, edges


def controls():
    """Compare reduced formulas to a by-triangle check on every coloring of K5."""
    pairs = list(combinations(range(5), 2))
    outside = range(2, 5)
    for bits in range(1 << len(pairs)):
        red = {edge for i, edge in enumerate(pairs) if (bits >> i) & 1}
        degrees = [sum(v in edge for edge in red) for v in range(5)]
        rows = [sum(1 << w for w in range(2) if tuple(sorted((u, w))) in red)
                for u in range(2)]
        columns = [sum(1 << u for u in range(2) if (u, v) in red) for v in outside]
        pages = dict.fromkeys(pairs, 0)
        for u, v, w in combinations(range(5), 3):
            sides = ((u, v), (u, w), (v, w))
            if (sides[0] in red) == (sides[1] in red) == (sides[2] in red):
                for side in sides:
                    pages[side] += 1
        feasible = all(p <= (1 if edge in red else 2) for edge, p in pages.items())
        formula, edges = instance(rows, columns, degrees, 1, 2, symmetry=False, low_slack=True)
        fixed = sum(1 << i for i, edge in enumerate(edges) if edge in red)
        if complete_fixed_edges(formula, edges, fixed) != feasible:
            raise ValueError(f"Reduced degree and codegree constraints disagree at {bits}")
        representatives = []
        for perm in permutations(outside):
            if any((columns[u-2], degrees[u]) != (columns[v-2], degrees[v])
                   for u, v in zip(outside, perm)):
                continue
            representatives.append(tuple(tuple(sorted((perm[u-2], perm[v-2]))) in red
                                         for u, v in edges))
        normalized = sum(bit << i for i, bit in enumerate(max(representatives)))
        formula, edges = instance(rows, columns, degrees, 1, 2, low_slack=True)
        if complete_fixed_edges(formula, edges, normalized) != feasible:
            raise ValueError(f"Equal-attachment symmetry control failed at {bits}")
    return 1024


def digest(path):
    h = sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 18), b""):
            h.update(chunk)
    return h.hexdigest()


def solver_path():
    if executable := shutil.which("cadical"):
        return Path(executable).resolve()
    candidates = sorted((Path.home() / ".elan/toolchains").glob("*/bin/cadical.exe"))
    if not candidates:
        raise RuntimeError("No local CaDiCaL executable")
    return candidates[-1].resolve()


def proof_control(solver):
    with TemporaryDirectory() as temp:
        cnf = Path(temp) / "conflict.cnf"
        proof = Path(temp) / "conflict.lrat"
        cnf.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="ascii")
        result = subprocess.run(
            [str(solver), "--plain", "--lrat", "--binary", str(cnf), str(proof)],
            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            timeout=10,
        )
        if result.returncode != 20:
            raise RuntimeError("Local solver did not certify the contradictory unit clauses")
        return replay(cnf, proof, binary=True)


def decode_model(case, edges, model):
    chosen = {int(part) for line in model.read_text(encoding="ascii").splitlines()
              if line.startswith("v ") for part in line.split()[1:]}
    if any((index in chosen) == (-index in chosen) for index in range(1, len(edges) + 1)):
        raise ValueError("Incomplete or inconsistent exterior assignment")
    red = [tuple(edge) for edge in case["low_red_edges"]]
    red += [(u, z) for z, mask in enumerate(case["exterior_masks"], 3)
            for u in range(3) if mask & (1 << u)]
    red += [edge for index, edge in enumerate(edges, 1) if index in chosen]
    graph = {"n": 25, "red_edges": sorted(red)}
    result = evaluate(graph)
    degrees = [sum(u in edge for edge in red) for u in range(25)]
    if result["violated_spines"] or degrees != [8] * 3 + [9] * 22:
        raise ValueError("Decoded model did not pass graph verification")
    return graph, result


def case_folder(folder, index, subcase=None):
    name = f"case-{index:02d}"
    if subcase is not None:
        name += f"-subcase-{subcase:02d}"
    return folder / name


def run_binary_lrat(folder, solver, conflict_limit, proof_limit, seconds):
    cnf, proof = folder / "formula.cnf", folder / "proof.lrat"
    model, log = folder / "model.out", folder / "solver.log"
    args = [str(solver), "--plain", "--lrat", "--binary", "--no-colors", f"--seed={SEED}",
            "-c", str(conflict_limit), "-w", str(model), str(cnf), str(proof)]
    start = monotonic()
    reason = "solver"
    with log.open("wb") as output:
        child = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=output, stderr=subprocess.STDOUT)
        try:
            while child.poll() is None:
                try:
                    child.wait(timeout=max(0, min(0.2, seconds - (monotonic() - start))))
                except subprocess.TimeoutExpired:
                    if free_bytes() < RESERVE:
                        reason = "memory"
                    elif monotonic() - start >= seconds:
                        reason = "deadline"
                    elif proof.exists() and proof.stat().st_size >= proof_limit:
                        reason = "proof_size"
                    if reason != "solver":
                        child.kill()
                        child.wait()
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()
    record = dict(status="UNKNOWN", stop_reason=reason, exit_code=child.returncode,
                  elapsed_seconds=round(monotonic() - start, 3), command=args,
                  proof_bytes=proof.stat().st_size if proof.exists() else 0)
    if child.returncode == 20:
        record.update(status="UNSAT", lrat=replay(cnf, proof, binary=True), proof_sha256=digest(proof))
    elif child.returncode == 10:
        record["status"] = "SAT"
    elif reason == "solver" and child.returncode != 0:
        raise RuntimeError(f"Unexpected solver exit {child.returncode}; inspect {log}")
    return record


def run_case(case, folder, solver, conflict_limit, proof_limit, seconds, *, subcase, split):
    folder.mkdir()
    forbid_k4 = case["low_graph"] == "P3"
    path_symmetry = split["short_arms"] == [3, 3]
    formula, edges = case_instance(case, forbid_k4=forbid_k4, split=split, path_symmetry=path_symmetry)
    cnf = folder / "formula.cnf"
    formula.write(cnf)
    record = dict(case=case["index"], subcase=subcase, low_graph=case["low_graph"],
                  attachment_counts=case["attachment_counts"], edge_variables=len(edges), forbid_k4=forbid_k4,
                  variables=formula.variables, clauses=len(formula.clauses), cnf_sha256=digest(cnf),
                  binary_lrat=True, path_symmetry=path_symmetry)
    del formula
    record.update(run_binary_lrat(folder, solver, conflict_limit, proof_limit, seconds))
    if record["status"] == "SAT":
        graph, result = decode_model(case, edges, folder / "model.out")
        (folder / "witness.json").write_text(json.dumps(graph), encoding="utf-8")
        record["verification"] = result
    (folder / "result.json").write_text(json.dumps(record, indent=2), encoding="utf-8")
    return record


def audit(folder):
    """Regenerate case formulas byte for byte and replay every reported proof."""
    results = json.loads((folder / "manifest.json").read_text())["cases"]
    cases = {case["index"]: case for case in read_cases()}
    additions = 0
    for record in results:
        if record["status"] != "UNSAT":
            continue
        case = cases[record["case"]]
        subcase = record.get("subcase")
        split = representatives(case)[subcase - 1] if subcase is not None else None
        source = case_folder(folder, case["index"], subcase)
        with TemporaryDirectory() as temp:
            check = Path(temp) / "formula.cnf"
            formula, _ = case_instance(case, forbid_k4=record.get("forbid_k4", False), split=split,
                                      path_symmetry=record.get("path_symmetry", False))
            formula.write(check)
            if digest(check) != record["cnf_sha256"] or digest(source / "formula.cnf") != digest(check):
                raise ValueError(f'Case {case["index"]} did not reproduce')
            if digest(source / "proof.lrat") != record["proof_sha256"]:
                raise ValueError(f'Case {case["index"]} has a different proof')
            proof = replay(check, source / "proof.lrat", binary=record.get("binary_lrat", False))
            if proof != record["lrat"]:
                raise ValueError(f'Case {case["index"]} replay totals changed')
            additions += proof["lrat_additions"]
    return additions


def progress(step, cases, **values):
    print("::orx:: " + json.dumps(dict(phase="completion", step=step, of=cases, m=values)),
          flush=True)


def main():
    limits = restrict(memory_mib=512, minimum_mib=160)
    print(json.dumps(limits), flush=True)
    conflict_limit = min(CONFLICTS, 500 * limits["memory_limit_mib"])
    # The proof is written to disk and replayed as a stream inside the capped job.
    proof_limit = PROOF_LIMIT
    assigned = read_cases()
    case, = [row for row in assigned if row["index"] == SCHEDULED_CASE]
    splits = representatives(case)
    selected = [(index, split) for index, split in enumerate(splits, 1) if index in SCHEDULED_SUBCASES]
    total = len(selected)
    if total != len(SCHEDULED_SUBCASES) or not total:
        raise ValueError("Schedule distinct, valid subcase numbers")
    seconds = SECONDS
    count = controls()
    solver = solver_path()
    version = subprocess.check_output([str(solver), "--version"], text=True, timeout=10).strip()
    proof_check = proof_control(solver)
    options = dict(solver_version=version, solver_sha256=digest(solver), case_count=1, subcase_count=total,
                   assigned_case_count=len(assigned), scheduled_cases=[SCHEDULED_CASE],
                   class_subcase_count=len(splits), scheduled_subcases=SCHEDULED_SUBCASES,
                   seed=SEED, per_subcase_conflicts=conflict_limit, per_subcase_seconds=seconds,
                   per_subcase_proof_limit_bytes=proof_limit,
                   controls=count, proof_control=proof_check, cases_sha256=digest(SPEC))
    print(json.dumps(options), flush=True)
    out = (Path.home() / ".local/share/openresearch/files/book-ramsey/theory-certificates"
           / "three-low-sat" / os.environ["ORX_RUN_ID"])
    out.mkdir(parents=True)
    if shutil.disk_usage(out).free < 256 << 20:
        raise RuntimeError("Insufficient space for the local proofs")
    shutil.copyfile(SPEC, out / "attachment-classes.json")
    (out / "fixed-edges.json").write_text(json.dumps(splits, indent=1), encoding="utf-8")
    records = []
    counts = Counter()
    progress(0, total)
    for subcase, split in selected:
        if free_bytes() < RESERVE:
            break
        record = run_case(case, case_folder(out, case["index"], subcase),
                          solver, conflict_limit, proof_limit, seconds, subcase=subcase, split=split)
        records.append(record)
        counts[record["status"]] += 1
        summary = {key: record[key] for key in
                   ("case", "subcase", "status", "elapsed_seconds", "stop_reason", "proof_bytes")}
        if record["status"] == "UNSAT":
            summary["lrat_replay"] = record["lrat"]
        print(json.dumps(summary), flush=True)
        progress(len(records), total, certified_unsat=counts["UNSAT"],
                 found_witness=counts["SAT"])
        if record["status"] == "SAT":
            break
    output = dict(options, cases=records, counts=dict(counts),
                  class_excluded=counts["UNSAT"] == len(splits),
                  unresolved=total - counts["UNSAT"] - counts["SAT"])
    (out / "manifest.json").write_text(json.dumps(output, indent=2), encoding="utf-8")
    print(json.dumps({"counts": counts, "unresolved": output["unresolved"],
                      "output": str(out)}), flush=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--controls"]:
        print(json.dumps({"labelled_controls": controls(), "searched_classes": len(read_cases())}))
    elif len(sys.argv) == 3 and sys.argv[1] == "--audit":
        print(json.dumps({"lrat_additions": audit(Path(sys.argv[2]))}))
    else:
        raise SystemExit("Usage: python -m theory.three_low_sat --controls | --audit RUN_FOLDER")
