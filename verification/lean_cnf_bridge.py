"""Check that the local CNF semantic theorems elaborate and can be imported."""

import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from baseline import baseline
from exact.local_driver import restrict
from verification.lean_lrat_ranges import RAMSEY_FILES, execute, sha


ROOT = Path(__file__).with_name("lean").resolve()
VERSION = "4.33.1"
THEOREMS = {
    "triangleBlock_sat_iff", "redBlueTriangle_sat", "trueCount_append_one",
    "literalTrue_negate", "counter_carry_sat", "counter_first_sat", "counter_increment_sat",
    "counter_overflow_sat", "triangleValue_on_spine", "counter_zero_sat",
    "trueCount_take_le", "counterClauses_sat", "counterAssignment_preserves",
    "trueCount_liftInputs", "freshCounter_sat",
}


def progress(phase, step, total, **metrics):
    print("::orx:: " + json.dumps({"phase": phase, "step": step, "of": total, "m": metrics}),
          flush=True)


def check(lean, args, env, log):
    rc, output, seconds, minimum_mib = execute([lean, "-j1", *args], env)
    log.write_text(output + "\n", encoding="utf-8")
    if rc or "sorryAx" in output:
        raise RuntimeError(f"Lean rejected {log.name}: {output}")
    return {"seconds": seconds, "minimum_available_mib": minimum_mib, "output": output}


def run():
    limits = restrict(memory_mib=680, minimum_mib=540)
    print("local caps", json.dumps(limits), flush=True)
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    lean = elan / "toolchains" / f"leanprover--lean4---v{VERSION}" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    out = RAMSEY_FILES / "lean-cnf-bridge" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    sources = [ROOT / name for name in ("RamseyCNFBridge.lean", "CheckRamseyCNFBridge.lean")]
    for source in sources:
        shutil.copyfile(source, out / source.name)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    progress("verify", 0, 1)
    print("1024 five-vertex colourings and K11,11", baseline(), flush=True)
    version = check(lean, ["--version"], env, out / "version.log")["output"]
    if f"version {VERSION}," not in version:
        raise RuntimeError(f"Unexpected Lean version: {version}")
    progress("verify", 1, 1)
    with TemporaryDirectory() as scratch:
        env["LEAN_PATH"] = scratch
        output_file = Path(scratch) / "RamseyCNFBridge.olean"
        progress("kernel", 0, 2)
        build = check(lean, ["--root", ROOT, "-o", output_file, sources[0]], env, out / "compile.log")
        progress("kernel", 1, 2)
        imported = check(lean, ["--root", ROOT, sources[1]], env, out / "import.log")
        lines = imported["output"].splitlines()
        exports = {line.split("'", 2)[1].removeprefix("RamseyCNF.") for line in lines if line.startswith("'RamseyCNF.")}
        if exports != THEOREMS:
            raise ValueError(f"Unexpected theorem list: {sorted(exports)}")
        shutil.copyfile(output_file, out / output_file.name)
    result = {
        "scope": "Local red/blue triangle, spine page and forward counter clauses.",
        "lean": version, "lean_sha256": sha(lean), "resources": limits,
        "source_sha256": {source.name: sha(source) for source in sources},
        "compiled_module_sha256": sha(out / "RamseyCNFBridge.olean"),
        "kernel_imported_theorems": sorted(exports), "import_examples": 4,
        "build": build, "import": imported,
    }
    (out / "report.json").write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result), flush=True)
    progress("kernel", 2, 2, kernel_imported_theorems=len(exports), import_examples=4)