"""Proof-producing SAT for the 25-vertex degree histogram (0, 0, 22, 3)."""

from collections import Counter
from itertools import combinations
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from baseline import baseline
from exact.general import complete_fixed_edges, edge_id, instance, lex_ge
from exact.local_driver import RESERVE, free_bytes, restrict
from exact.lrat import replay
from exact.page_cnf import Formula
from theory.three_low_sat import (CONFLICTS, SEED, controls, digest,
                                  interval, proof_control, run_binary_lrat, solver_path)
from verifier import evaluate


SPEC = Path(__file__).with_name("unique-ten-profiles.json")
HISTOGRAM = [0, 0, 22, 3]
TARGET_INDEX = 2
ORIGINAL_CNF = "5ce347f695578043c6ae4b72edfb063162eb3e74c23608246cb026c24519607b"
PROOF_LIMIT = 64 << 20
SECONDS = 60


def root_instance(profile):
    """Fix the root and its induced red neighborhood, then complete all other edges."""
    formula, edges = instance(25, 3, 10, lex=False, degree_cut=False)
    ids = {edge: i for i, edge in enumerate(edges, 1)}
    red = set(map(tuple, profile["red_inside"]))
    fixed = {edge: edge in red for edge in combinations(range(1, 11), 2)}
    if not red <= fixed.keys():
        raise ValueError("A fixed neighborhood edge is outside the neighborhood")
    fixed.update({(0, v): v <= 10 for v in range(1, 25)})
    for edge, value in fixed.items():
        formula.clause(ids[edge] if value else -ids[edge])

    degree_ten = []
    for u in range(1, 25):
        promoted = formula.variable()
        degree_ten.append(promoted)
        neighbors = [edge_id(ids, u, v) for v in range(25) if v != u]
        # The negated promotion bit raises the permitted red degree from 9 to 10.
        interval(formula, [*neighbors, -promoted], 10, 10)
    interval(formula, degree_ten, 2, 2)

    # Each red K4 would have degree sum at most 12 + 21. The given
    # histogram forces a sum of at least 36. The listed roots are triangle-free.
    for vertices in combinations(range(25), 4):
        sides = tuple(combinations(vertices, 2))
        if all(fixed.get(edge, True) for edge in sides):
            formula.clause(*(-ids[edge] for edge in sides if edge not in fixed))

    # All swaps among the fourteen blue neighbors preserve the fixed colors.
    for u, v in combinations(range(11, 25), 2):
        lex_ge(formula, [(edge_id(ids, u, w), edge_id(ids, v, w))
                         for w in range(1, 25) if w not in (u, v)])
    return formula, edges


def promotion_control():
    formula = Formula(5)
    interval(formula, [1, 2, 3, 4, -5], 2, 2)
    for assignment in range(32):
        degree = (assignment & 15).bit_count()
        promotion = assignment >> 4
        if complete_fixed_edges(formula, range(5), assignment) != (degree == 1 + promotion):
            raise ValueError("Degree promotion encoding disagrees with its truth table")
    return 32


def verify_model(folder, edges):
    model = (folder / "model.out").read_text().splitlines()
    positives = {int(x) for line in model if line.startswith("v ")
                 for x in line.split()[1:] if int(x) > 0}
    red = [edge for i, edge in enumerate(edges, 1) if i in positives]
    graph = {"n": 25, "red_edges": red}
    degrees = [sum(u in edge for edge in red) for u in range(25)]
    result = evaluate(graph, 3, 10)
    if degrees[0] != 10 or sorted(degrees) != [9] * 22 + [10] * 3 or len(red) != 114 or result["violated_spines"]:
        raise ValueError("The decoded witness fails the degree or page checks")
    (folder / "witness.json").write_text(json.dumps(graph), encoding="utf-8")
    return result


def audit(folder):
    records = json.loads((folder / "manifest.json").read_text())["profiles"]
    profiles = json.loads(SPEC.read_text())
    additions = 0
    for record in records:
        if record["status"] != "UNSAT":
            continue
        source = folder / f'profile-{record["index"]:02d}'
        formula, _ = root_instance(profiles[record["index"] - 1])
        with TemporaryDirectory() as temp:
            cnf = Path(temp) / "formula.cnf"
            formula.write(cnf)
            if digest(cnf) != record["cnf_sha256"] or digest(source / cnf.name) != digest(cnf):
                raise ValueError("The archived CNF does not reproduce")
            proof = source / "proof.lrat"
            if digest(proof) != record["proof_sha256"]:
                raise ValueError("The proof hash differs")
            checked = replay(cnf, proof, binary=True)
            if checked != record["lrat"]:
                raise ValueError("The proof replay differs")
            additions += checked["lrat_additions"]
    return additions


def run():
    limits = restrict(memory_mib=512, minimum_mib=300)
    print(json.dumps(limits), flush=True)
    print('::orx:: {"phase":"verify","step":0,"of":1}', flush=True)
    print("Baseline:", json.dumps(baseline()), flush=True)
    solver = solver_path()
    profiles = json.loads(SPEC.read_text())
    if len(profiles) != 8 or len({p["profile"] for p in profiles}) != 8:
        raise ValueError("The degree-ten neighborhood catalogue must contain eight unique profiles")
    scheduled = [(TARGET_INDEX, profiles[TARGET_INDEX - 1])]
    conflicts = CONFLICTS
    out = (Path.home() / ".local/share/openresearch/files/book-ramsey/theory-certificates"
           / "three-degree-ten-sat" / os.environ["ORX_RUN_ID"])
    out.mkdir(parents=True)
    if shutil.disk_usage(out).free < 512 << 20:
        raise RuntimeError("Insufficient disk space for the eight local proofs")
    (out / SPEC.name).write_bytes(SPEC.read_bytes())
    metadata = dict(histogram=HISTOGRAM, root_profiles=8, scheduled_profiles=[TARGET_INDEX],
                    root_profile_sha256=digest(SPEC), original_cnf_sha256=ORIGINAL_CNF,
                    solver_version=subprocess.check_output([str(solver), "--version"], text=True).strip(),
                    solver_sha256=digest(solver), seed=SEED, controls=controls(), promotion_controls=promotion_control(),
                    proof_control=proof_control(solver), per_profile_conflicts=conflicts,
                    per_profile_seconds=SECONDS, per_profile_proof_bytes=PROOF_LIMIT)
    print(json.dumps(metadata), flush=True)
    print('::orx:: {"phase":"verify","step":1,"of":1}', flush=True)
    totals = Counter()
    records = []
    for step, (index, profile) in enumerate(scheduled, 1):
        if free_bytes() < RESERVE:
            break
        folder = out / f"profile-{index:02d}"
        folder.mkdir()
        formula, edges = root_instance(profile)
        cnf = folder / "formula.cnf"
        formula.write(cnf)
        record = dict(index=index, profile=profile["profile"], cnf_sha256=digest(cnf),
                      variables=formula.variables, clauses=len(formula.clauses))
        if record["cnf_sha256"] != ORIGINAL_CNF:
            raise ValueError("The rerun CNF differs from the original")
        del formula
        record.update(run_binary_lrat(folder, solver, conflicts, PROOF_LIMIT, SECONDS))
        if record["status"] == "SAT":
            record["verification"] = verify_model(folder, edges)
        (folder / "result.json").write_text(json.dumps(record, indent=2), encoding="utf-8")
        records.append(record)
        totals[record["status"]] += 1
        print(json.dumps({key: record[key] for key in
                          ("index", "profile", "status", "stop_reason", "proof_bytes", "elapsed_seconds")}
                         | {"lrat_replay": record.get("lrat")}), flush=True)
        print("::orx:: " + json.dumps(dict(phase="completion", step=step, of=len(scheduled),
                                          m=dict(certified_unsat=totals["UNSAT"],
                                                 found_witness=totals["SAT"]))), flush=True)
        if record["status"] == "SAT":
            break
    result = dict(metadata, profiles=records, counts=dict(totals),
                  histogram_excluded=totals["UNSAT"] == 8)
    (out / "manifest.json").write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(dict(counts=totals, unvisited=len(scheduled)-len(records), output=str(out))), flush=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=Path)
    arguments = parser.parse_args()
    if arguments.audit is None:
        run()
    else:
        print(json.dumps({"lrat_additions": audit(arguments.audit)}))
