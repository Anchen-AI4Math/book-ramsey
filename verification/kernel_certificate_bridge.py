"""Elaborate the graph-to-LRAT interface and replay its declarations with Lean's kernel."""

import json
import os
from pathlib import Path
import re
import shutil

from baseline import baseline
from exact.local_driver import restrict
from verification.lean_lrat_ranges import RAMSEY_FILES, execute, sha


MODULES = ("BookRamseyCertificate", "RamseyCNFBridge", "BookRamseyPageCertificate",
           "BookRamseyCertificateChecks")
VERSION = "4.33.1"
THEOREMS = {
    "sat_iff_clauses", "excludes_of_unsat", "excludes_of_lrat", "excludes_cover_of_unsat",
    "excludes_cover", "degreeTen_partition", "excludes_degreeTen_of_unsat", "excludes_degreeTen",
    "excludes_triangle_counter", "opposite_unsat", "square_unsat", "opposite_has_no_assignment",
    "compatible_rejected", "empty_trace_rejected", "count_twelve", "count_thirteen",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SOURCE_RANGES = (RAMSEY_FILES / "lean-earlier-ten-ranges" /
                 "02885db9-4524-485f-88e0-75ee04aee909" / "combined-lean-coverage.json")
SOURCE_RANGES_SHA = "9b03bb445987f672092bbd26ce672d65a8da0c30f6d0086b7f5a5b89dc13e18e"


def read_axioms(output, expected=THEOREMS):
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    result = {}
    for name, values in re.findall(pattern, output):
        deps = [value.strip() for value in values.split(",") if value.strip()]
        if set(deps) - AXIOMS:
            raise ValueError(f"Unexpected axiom in {name}: {deps}")
        result[name] = deps
    if {name.split(".")[-1] for name in result} != expected:
        raise ValueError(f"Incomplete kernel axiom report: {list(result)}")
    return result


def run():
    limits = restrict(memory_mib=1024, minimum_mib=560)
    out = RAMSEY_FILES / "lean-certificate-bridge" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True)
    print("local caps", json.dumps(limits), flush=True)
    baseline_record = baseline()
    print("1024 five-vertex colorings and K11,11", baseline_record, flush=True)
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    bin_dir = elan / "toolchains" / ("leanprover--lean4---v" + VERSION) / "bin"
    lean = bin_dir / ("lean.exe" if os.name == "nt" else "lean")
    checker = lean.with_name("leanchecker" + lean.suffix)
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1")
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    rc, version, _, _ = execute([lean, "--version"], env)
    if rc or f"version {VERSION}," not in version:
        raise RuntimeError(f"Unexpected Lean executable: {version}")
    receipt = {"version": version, "resources": limits, "baseline": baseline_record,
               "lean_sha256": sha(lean), "leanchecker_sha256": sha(checker), "modules": []}
    sources = Path(__file__).with_name("lean")
    print("::orx:: " + json.dumps({"phase":"elaborate","step":0,"of":len(MODULES)}), flush=True)
    for i, name in enumerate(MODULES, 1):
        src = out / (name + ".lean")
        shutil.copyfile(sources / src.name, src)
        olean = out / (name + ".olean")
        command = [lean, "-j1", "-R", out, "-o", olean, src]
        rc, output, seconds, free = execute(command, env, timeout=75)
        (out / (name + ".log")).write_text(output + "\n", encoding="utf8")
        if rc or not olean.exists() or "declaration uses 'sorry'" in output:
            raise RuntimeError(f"Lean rejected {name}: {output}")
        if name == "BookRamseyCertificateChecks":
            receipt["axioms"] = read_axioms(output)
        receipt["modules"].append({"name": name, "source_sha256": sha(src),
                                   "olean_sha256": sha(olean), "seconds": seconds,
                                   "minimum_available_mib": free})
        print("Elaborated", name, flush=True)
        print("::orx:: " + json.dumps({"phase": "elaborate", "step": i, "of": len(MODULES),
                                      "m": {"imported_modules": i}}), flush=True)
    print("::orx:: " + json.dumps({"phase":"kernel","step":0,"of":len(MODULES)}), flush=True)
    for i, record in enumerate(receipt["modules"], 1):
        name = record["name"]
        rc, output, seconds, free = execute([checker, "--verbose", name], env, timeout=75)
        (out / (name + "-kernel.log")).write_text(output + "\n", encoding="utf8")
        if rc or f"replaying {name}" not in output:
            raise RuntimeError(f"Kernel replay failed for {name}: {output}")
        record.update(kernel_seconds=seconds, kernel_minimum_available_mib=free)
        print("Kernel replayed", name, flush=True)
        print("::orx:: " + json.dumps({"phase": "kernel", "step": i, "of": len(MODULES),
                                      "m": {"replayed_modules": i}}), flush=True)
    if sha(SOURCE_RANGES) != SOURCE_RANGES_SHA:
        raise ValueError("The source manifest for the six archived inputs changed")
    archived = json.loads(SOURCE_RANGES.read_bytes())
    intervals = [case["range"] for case in archived["leaves"]]
    if intervals != [[1, 4], [5, 9], [10, 12], [13, 15], [16, 20], [21, 25]]:
        raise ValueError("Archived interval order differs from degreeTenInterval")
    receipt["intervals"] = intervals
    receipt["archived_inputs"] = [{key: leaf[key] for key in ("range", "cnf_sha256", "proof_sha256")}
                                  for leaf in archived["leaves"]]
    receipt["native_replay_manifest_sha256"] = SOURCE_RANGES_SHA
    receipt["covered_counts"] = 25
    receipt["closed_controls"] = {"semantic_unsat": 2, "checker_rejections": 2}
    receipt["open_premises"] = ["The graph encoding gives the exact six formulas a model.",
                                "The concrete six LRAT check equalities are kernel terms."]
    shutil.copyfile(sources / "README-certificate-bridge.md", out / "README.md")
    manifest = out / "manifest.json"
    manifest.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf8")
    print("Kernel-replayed", len(THEOREMS), "named theorems, 6 intervals, 25 counts,"
          " 2 semantic UNSAT and 2 checker rejection controls. Manifest SHA-256", sha(manifest), flush=True)


if __name__ == "__main__":
    run()
