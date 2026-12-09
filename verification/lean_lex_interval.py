"""Check Lean lexicographic and interval clauses against the archived encoder."""

from itertools import combinations, product
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from baseline import baseline
from exact.general import edge_id, lex_ge
from exact.local_driver import restrict
from exact.page_cnf import Formula
from theory.three_low_sat import interval
from verification.lean_cnf_bridge import ROOT, VERSION, check, progress
from verification.lean_lrat_ranges import RAMSEY_FILES, execute, sha


MODULES = ("RamseyCNFBridge", "RamseyStructuralCNF", "RamseyLexIntervalCNF")
BOUNDS = ((1, 4), (5, 9), (10, 12), (13, 15), (16, 20), (21, 25))
THEOREMS = {
    "lexGuard_sat_iff", "lexClauses_sat", "intervalClauses_sat", "wordRank_lt",
    "lexGood_iff_rank", "greatestWord_exists", "freshLex_sat", "lexGood_filter_fixed",
}


def expected_blocks():
    for n in range(9):
        yield ("small", n, 2*n, [(i+1, i+n+1) for i in range(n)])
    edges = list(combinations(range(25), 2))
    ids = {edge: i for i, edge in enumerate(edges, 1)}
    for i, (u, v) in enumerate(combinations(range(11, 25), 2)):
        pairs = [(edge_id(ids, u, w), edge_id(ids, v, w)) for w in range(1, 25) if w not in (u, v)]
        yield ("outside", i, 300, pairs)
    for i, (swap, shift, sign) in enumerate(product((False, True), range(8), (-1, 1))):
        permutation = list(range(25))
        if swap:
            permutation[1:3] = [2, 1]
        for j in range(8):
            permutation[3+j] = 3 + (shift+sign*j) % 8
        pairs = []
        for u, v in edges:
            if u == 0 or v <= 10:
                continue
            original = ids[u, v]
            moved = edge_id(ids, permutation[u], permutation[v])
            if original != moved:
                pairs.append((original, moved))
        yield ("ring", i, 300, pairs)
    for i, bounds in enumerate(BOUNDS):
        yield ("interval", i, 24, bounds)


def compare_blocks(output):
    rows = iter(output.splitlines())
    totals = {}
    cases = []
    for tag, index, variables, inputs in expected_blocks():
        formula = Formula(variables)
        if tag == "interval":
            lo, hi = inputs
            interval(formula, list(range(1, 25)), lo-1, hi-1)
        else:
            lex_ge(formula, inputs)
        headline = next(rows)
        if headline != f"p {tag} {index} {len(formula.clauses)}":
            raise ValueError(f"Unexpected Lean block heading: {headline}")
        for row, clause in enumerate(formula.clauses):
            if tuple(map(int, next(rows).split())) != clause:
                raise ValueError(f"Clause mismatch in {tag} block {index}, clause {row + 1}")
        count = len(formula.clauses)
        totals[tag] = totals.get(tag, 0) + count
        cases.append({"family": tag, "index": index, "clauses": count})
    if next(rows, None) is not None:
        raise ValueError("Extra Lean-emitted counter blocks")
    return cases, totals


def run():
    limits = restrict(memory_mib=680, minimum_mib=540)
    print("local caps", json.dumps(limits), flush=True)
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    lean = elan / "toolchains" / f"leanprover--lean4---v{VERSION}" / "bin" / (
        "lean.exe" if os.name == "nt" else "lean"
    )
    out = RAMSEY_FILES / "lean-lex-interval" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    probe = ROOT / "CheckRamseyLexIntervalCNF.lean"
    comparison = ROOT / "CompareRamseyLexIntervalCNF.lean"
    for source in [*(ROOT / f"{name}.lean" for name in MODULES), probe, comparison]:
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
        progress("kernel", 0, 4)
        for step, module in enumerate(MODULES, 1):
            output = Path(scratch) / f"{module}.olean"
            check(lean, ["--root", ROOT, "-o", output, ROOT / f"{module}.lean"], env,
                  out / f"{module}.log")
            shutil.copyfile(output, out / output.name)
            progress("kernel", step, 4)
        imported = check(lean, ["--root", ROOT, probe], env, out / "import.log")
        exports = {line.split("'")[1].removeprefix("RamseyCNF.")
                   for line in imported["output"].splitlines() if line.startswith("'RamseyCNF.")}
        if exports != THEOREMS:
            raise ValueError(f"Unexpected theorem list: {sorted(exports)}")
        progress("kernel", 4, 4, kernel_imported_theorems=len(exports))
        progress("compare", 0, 1)
        rc, output, seconds, free = execute([lean, "-j1", "--run", comparison], env)
        if rc:
            raise RuntimeError(output)
        cases, totals = compare_blocks(output)
    report = {"lean": version, "lean_sha256": sha(lean), "resources": limits,
              "imported_theorems": sorted(exports), "import_examples": 2,
              "matched_blocks": len(cases), "matched_clauses_by_family": totals,
              "minimum_available_mib": free, "comparison_seconds": seconds, "cases": cases}
    (out / "report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print("Matched block clauses", totals, flush=True)
    progress("compare", 1, 1, matched_blocks=len(cases), matched_clauses=sum(totals.values()))