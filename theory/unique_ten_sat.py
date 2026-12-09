"""Test the fixed C8 plus two isolates root using only the book bounds."""

from collections import Counter
from itertools import combinations
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from baseline import baseline
from exact.general import controls, edge_id, instance, lex_ge
from exact.local_driver import RESERVE, free_bytes, restrict
from exact.lrat import replay
from theory.three_low_sat import SEED, digest, proof_control, run_binary_lrat, solver_path
from verifier import evaluate


SPEC = Path(__file__).with_name("unique-ten-profiles.json")
OPEN_INDICES = (2,)
SECONDS = 180
CONFLICTS = 1_000_000
PROOF_LIMIT = 192 << 20


def root_group(f, edges, profile):
    ids = {e:i for i,e in enumerate(edges,1)}
    colored = set(map(tuple,profile["red_inside"]))
    seen = set()
    for swap in (False,True):
        for shift in range(8):
            for sign in (-1,1):
                perm = list(range(25))
                if swap:
                    perm[1],perm[2] = 2,1
                for i in range(8):
                    perm[3+i] = 3+(shift+sign*i)%8
                assert tuple(perm) not in seen
                seen.add(tuple(perm))
                assert {tuple(sorted((perm[i],perm[j]))) for i,j in colored}==colored
                moved = []
                for (u,v),edge in ids.items():
                    if u==0 or v<=10:
                        continue
                    image = edge_id(ids,perm[u],perm[v])
                    if image!=edge:
                        moved.append((edge,image))
                lex_ge(f,moved)
    assert len(seen)==32


def root_instance(profile):
    """Fix the root and its induced red neighborhood, then complete all other edges."""
    if profile["profile"]!="P1 P1 C8":
        raise ValueError("The label symmetry requires the eight-cycle root")
    formula, edges = instance(25, 3, 10, lex=False, degree_cut=False)
    ids = {edge: i for i, edge in enumerate(edges, 1)}
    red = set(map(tuple, profile["red_inside"]))
    fixed = {edge: edge in red for edge in combinations(range(1, 11), 2)}
    if not red <= fixed.keys():
        raise ValueError("A fixed neighborhood edge is outside the neighborhood")
    fixed.update({(0, v): v <= 10 for v in range(1, 25)})
    for edge, value in fixed.items():
        formula.clause(ids[edge] if value else -ids[edge])

    # All swaps among the fourteen blue neighbors preserve the fixed colors.
    for u, v in combinations(range(11, 25), 2):
        lex_ge(formula, [(edge_id(ids, u, w), edge_id(ids, v, w))
                         for w in range(1, 25) if w not in (u, v)])
    root_group(formula,edges,profile)
    return formula, edges


def verify_model(folder, edges, profile):
    model = (folder / "model.out").read_text().splitlines()
    positives = {int(x) for line in model if line.startswith("v ")
                 for x in line.split()[1:] if int(x) > 0}
    red = [edge for i, edge in enumerate(edges, 1) if i in positives]
    graph = {"n": 25, "red_edges": red}
    result = evaluate(graph, 3, 10)
    root_neighbors = {v for u,v in red if u==0}
    red_inside = {(u,v) for u,v in red if u in root_neighbors and v in root_neighbors}
    if (root_neighbors!=set(range(1,11)) or red_inside!=set(map(tuple,profile["red_inside"]))
            or result["violated_spines"]):
        raise ValueError("The decoded witness fails its fixed-root or book check")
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
    scheduled = [(i, profiles[i - 1]) for i in OPEN_INDICES]
    conflicts = CONFLICTS
    out = (Path.home() / ".local/share/openresearch/files/book-ramsey/theory-certificates"
           / "direct-book-only-c8" / os.environ["ORX_RUN_ID"])
    out.mkdir(parents=True)
    if shutil.disk_usage(out).free < 512 << 20:
        raise RuntimeError("Insufficient disk space for the CNF and proof")
    (out / SPEC.name).write_bytes(SPEC.read_bytes())
    metadata = dict(nonroot_degrees_unrestricted=True, red_pages=2, blue_pages=9,
                    fixed_edges=69, root_automorphisms=32, scheduled_profiles=list(OPEN_INDICES),
                    root_profile_sha256=digest(SPEC),
                    solver_version=subprocess.check_output([str(solver), "--version"], text=True).strip(),
                    solver_sha256=digest(solver), seed=SEED, controls=controls(),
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
        del formula
        record.update(run_binary_lrat(folder, solver, conflicts, PROOF_LIMIT, SECONDS))
        if record["status"] == "SAT":
            record["verification"] = verify_model(folder, edges,profile)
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
                  all_scheduled_shapes_excluded=totals["UNSAT"] == len(scheduled))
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
