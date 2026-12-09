"""Extract, refute and test every single-clause deletion of the order-25 C8 core."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import subprocess

from exact.local_driver import check_pressure, restrict
from exact.lrat import read_cnf, replay, text_steps
from verification.eight_cycle_kernel_leaf import ARCHIVE, HASHES, LEAF, ROOT


def dimacs_line(items):
    return " ".join(map(str, items)) + "\n"


def deletion_models(rows):
    """True DIMACS variables; all other variables take the value false."""
    (p, q), ys, zs = rows[:3]
    assert set(ys).isdisjoint(zs) and {p, q}.isdisjoint([*ys, *zs])
    assert rows[3:] == [(-y, -p) for y in ys] + [(-z, -q) for z in zs]
    models = [[ys[0], zs[0]], [p, zs[0]], [q, ys[0]]]
    models.extend([p, y, zs[0]] for y in ys)
    models.extend([q, ys[0], z] for z in zs)
    for omitted, picked in enumerate(models):
        true_vars = set(picked)
        failed = [j for j, row in enumerate(rows)
                  if not any((abs(lit) in true_vars) == (lit > 0) for lit in row)]
        if failed != [omitted]:
            raise ValueError(f"Model {omitted + 1} violates rows {failed}")
    return models


def build(out):
    for name, digest in HASHES.items():
        if hashlib.sha256((LEAF / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Archive mismatch for {name}")
    variables, source = read_cnf(LEAF / "formula.cnf")
    take = [2, 14, 15, *range(17, 151)]
    rows = [source[j] for j in take]
    if len(source) != 151 or [len(r) for r in rows[:3]] != [2, 67, 67]:
        raise ValueError("Unexpected core shape")
    cnf, proof = out / "core.cnf", out / "core.lrat"
    cnf.write_bytes((f"p cnf {variables} {len(rows)}\n" + "".join(
        dimacs_line([*row, 0]) for row in rows)).encode("ascii"))
    index = {original: reduced for reduced, original in enumerate(take, 1)}
    steps = []
    with (LEAF / "proof.lrat").open(encoding="ascii") as stream:
        for old, clause, hints in text_steps(stream):
            index[old] = len(index) + 1
            steps.append(dimacs_line([index[old], *clause, 0, *[index[h] for h in hints], 0]))
    proof.write_bytes("".join(steps).encode("ascii"))
    result = replay(cnf, proof)
    models = deletion_models(rows)
    (out / "deletions.json").write_text(json.dumps(
        [{"original_row": j, "true_variables": m} for j, m in zip(take, models, strict=True)],
        indent=2), encoding="utf8")
    shutil.copyfile(ROOT / "verification/lean/EightCycleEssentialRows.lean",
                    out / "EightCycleEssentialRows.lean")
    check_pressure()
    return {**result, "positive_widths": [len(row) for row in rows[:3]], "deletion_models": len(models),
            "declared_variables": variables, "occurring_variables": len({abs(l) for r in rows for l in r}),
            "inputs": HASHES, "core_sha256": hashlib.sha256(cnf.read_bytes()).hexdigest(),
            "refutation_sha256": hashlib.sha256(proof.read_bytes()).hexdigest()}


def run():
    caps = restrict(144, 80)
    print("local resources", caps, flush=True)
    env = os.environ.copy()
    env.pop("ORX_RUN_ID", None)
    subprocess.run([sys.executable, "baseline.py"], env=env, cwd=ROOT, check=True)
    out = ARCHIVE / "eight-cycle-three-positive" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    report = build(out)
    print(json.dumps(report), flush=True)
    (out / "result.json").write_text(json.dumps(report, indent=2), encoding="utf8")
    print("::orx:: " + json.dumps(dict(phase="core", step=1, of=1, m=dict(
        certified_unsat=1, deletion_models=report["deletion_models"]))), flush=True)
