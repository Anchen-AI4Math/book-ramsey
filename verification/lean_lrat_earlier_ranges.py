"""Replay the four earlier degree-ten intervals using Lean Std LRAT."""

import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from baseline import baseline
from exact.local_driver import restrict
from verification.lean_lrat_ranges import (
    RAMSEY_FILES, SOURCE, check_interval, controls, default_lean, make_checker, sha,
)


SOURCE_RUN = "dee75dc1-d830-4436-bdb9-229fa8ea4423"
INTERVALS = ((21, 25), (16, 20), (1, 4), (5, 9))


def progress(phase, step, total, **metrics):
    print("::orx:: " + json.dumps({"phase": phase, "step": step, "of": total, "m": metrics}),
          flush=True)


def run():
    limits = restrict(memory_mib=560, minimum_mib=280)
    print("local caps", json.dumps(limits), flush=True)
    out = RAMSEY_FILES / "lean-earlier-ten-ranges" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(SOURCE, out / SOURCE.name)
    proof_folder = RAMSEY_FILES / "all-ten-pages" / SOURCE_RUN
    audit_file = proof_folder / "prism-audit.json"
    previous = json.loads(audit_file.read_bytes())
    proven = {tuple(row["interval"]): row for row in previous["ranges"] if row["status"] == "UNSAT"}
    assert set(proven) == set(INTERVALS)
    assert previous["total_steps"] == sum(row["steps"] for row in proven.values()) == 605859

    lean = default_lean()
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    progress("verify", 0, 1)
    print("1024 five-vertex colourings and K11,11", baseline(), flush=True)
    with TemporaryDirectory() as scratch:
        tmp = Path(scratch)
        checker, build = make_checker(lean, tmp, out, env)
        samples = controls(tmp, checker, env)
        manifest = {
            "build": build, "resource_limits": limits, "controls": samples,
            "source_run": SOURCE_RUN, "formula_audit_sha256": sha(audit_file), "intervals": [],
        }
        (out / "controls.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
        progress("verify", 1, 1, lean_controls_passed=len(samples))
        progress("replay", 0, 4)
        for ordinal, (lo, hi) in enumerate(INTERVALS, 1):
            source = proven[lo, hi]
            cnf = proof_folder / f"count-{lo:02d}-{hi:02d}" / "formula.cnf"
            with cnf.open(encoding="ascii") as stream:
                p, fmt, variables, clauses = stream.readline().split()
            assert (p, fmt, int(clauses)) == ("p", "cnf", source["clauses"])
            record = check_interval(
                {**source, "range": [lo, hi], "variables": int(variables)},
                proof_folder, tmp, checker, env,
            )
            manifest["intervals"].append(record)
            (out / f"{lo}-{hi}.json").write_text(json.dumps(record, indent=2), encoding="utf-8")
            print("Lean check", json.dumps(record), flush=True)
            progress("replay", ordinal, 4, lean_accepted=ordinal,
                     lrat_additions=sum(row["additions"] for row in manifest["intervals"]))
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")