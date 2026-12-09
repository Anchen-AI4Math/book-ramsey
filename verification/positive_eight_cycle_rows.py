"""Check positive selector coverage, separately for all sixteen outer vertices."""
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

from exact.local_driver import check_pressure, restrict
from verification.eight_cycle_kernel_leaf import HASHES, LEAF


ROOT = Path(__file__).resolve().parents[1]
FILES = LEAF.parents[2]
LEAF_RUN = "987b8c6c-0c78-4b67-9f70-2c67e6d4b3dd"
PIN = "eee1eb8a83ce024253f367052babd8c2de02be79b8a8ab5000f2cf37d2c64e69"
MASKS = sorted(sum(1 << i for i in c) for c in combinations(range(16), 6))


def row_constraints(attachments, v):
    a = attachments[v]
    forbidden = sum(1 << j for j, col in enumerate(attachments) if a == col)
    bounds = []
    for j in range(8):
        ring = (1 << ((j-1) % 8)) | (1 << ((j+1) % 8))
        attached = sum(1 << i for i, col in enumerate(attachments) if col & (1 << j))
        # For a blue spine between two red-degree-nine vertices, common
        # blue pages = 5 + common red neighbours on 25 vertices.
        cap = (2 if a & (1 << j) else 4) - (ring & a).bit_count()
        assert cap >= 0
        bounds.append((attached, cap))
    return forbidden, bounds


def prepare(work):
    archive = FILES / "lean-eight-cycle-leaf" / LEAF_RUN / "ArchivedEightCycleLeaf.lean"
    if sha256(archive.read_bytes()).hexdigest() != PIN:
        raise ValueError("Unexpected Lean leaf")
    shutil.copyfile(archive, work / archive.name)
    shutil.copyfile(ROOT / "verification/lean/OuterRowCoverage.lean", work / "OuterRowCoverage.lean")
    cnf = LEAF / "formula.cnf"
    if sha256(cnf.read_bytes()).hexdigest() != HASHES[cnf.name]:
        raise ValueError("Unexpected DIMACS")
    fields = [list(map(int, line.split())) for line in cnf.read_text().splitlines()[1:17]]
    assert all(row[-1] == 0 and all(x > 0 for x in row[:-1]) for row in fields)
    attachment = list((LEAF.parent / "catalogue/designs-02.bin").read_bytes()[1:17])
    assert len(attachment) == 16 and all(a.bit_count() == 3 for a in attachment)
    assert all(sum((a >> j) & 1 for a in attachment) == 6 for j in range(8))
    pool = ["module", "public import OuterRowCoverage", "@[expose] public section",
            "namespace OuterRowCoverage", "def bytePool : Nat → List Nat"]
    for k in range(9):
        pool.append(f"  | {k} => {[x for x in range(256) if x.bit_count() == k]}")
    pool += ["  | _ => []", "def byteCheck (x : Nat) : Bool :=",
             "  (pop8 x == ((List.range 8).filter (fun j => x.testBit j)).length) &&",
             "  (bytePool (pop8 x)).contains x"]
    for b in range(16):
        pool.append(f"theorem byte{b} : (List.range' {16*b} 16).all byteCheck = true := by decide +kernel")
    pool += ["theorem byte_checked {x : Nat} (h : x < 256) : byteCheck x = true := by",
             "  apply byByteBlock _ _ h", "  intro b hb", "  match b with"]
    for b in range(16):
        pool.append(f"  | {b} => exact byte{b}")
    pool += ["  | n+16 => omega",
             "theorem pool_checked : poolOK bytePool = true := by",
             "  apply List.all_eq_true.mpr", "  intro x hx",
             "  exact (Bool.and_eq_true_iff.mp (byte_checked (List.mem_range.mp hx))).2",
             "theorem pop8_spec {x : Nat} (h : x < 256) :",
             "    pop8 x = ((List.range 8).filter (fun j => x.testBit j)).length :=",
             "  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (byte_checked h)).1",
             "end OuterRowCoverage"]
    (work / "OuterBytePool.lean").write_text("\n".join(pool)+"\n", encoding="utf8")
    widths = {}
    for v, clause in enumerate(fields):
        ids = [x-1 for x in clause[:-1]]
        forbidden, bounds = row_constraints(attachment, v)
        allowed = [(index, mask) for index, mask in enumerate(MASKS)
                   if not (mask & forbidden) and all((mask & m).bit_count() <= k for m, k in bounds)]
        assert ids == [8008*v+i for i, _ in allowed]
        widths[v] = len(ids)
        steps = ["module", "public import OuterBytePool", "public import ArchivedEightCycleLeaf",
                 "@[expose] public section", "open OuterRowCoverage",
                 f"namespace OuterPositive{v:02}", "set_option maxHeartbeats 10000000",
                 "set_option maxRecDepth 32768",
                 f"def limits : Limits := ⟨{forbidden}, {bounds}⟩",
                 f"def ids : List Nat := {ids}",
                 f"theorem archive_clause : ArchivedEightCycle.archivedRows[{v}]? = some (ids.map (fun i => (i,true))) := by decide +kernel"]
        masks = [m for _, m in allowed]
        for b in range(16):
            start = 16*b
            names = []
            for hi in range(start, start+16):
                name = f"high{hi}"
                names.append(name)
                expected = [m for m in masks if m >> 8 == hi]
                steps.append(f"theorem {name} : accepted bytePool limits {hi} = {expected} := by decide +kernel")
            joined = " ++ ".join(f"accepted bytePool limits {i}" for i in range(start, start+16))
            expected = [m for m in masks if m >> 12 == b]
            steps += [f"theorem block{b} : part bytePool limits {b} = {expected} := by",
                      f"  change {joined} ++ [] = _", "  rw ["+", ".join(names)+"]"]
        joined = " ++ ".join(f"part bytePool limits {b}" for b in range(16))
        steps += ["theorem catalogued : catalogue bytePool limits = ids.map maskOf := by",
                  f"  change {joined} ++ [] = _",
                  "  rw ["+", ".join(f"block{b}" for b in range(16))+"] <;> decide +kernel",
                  "theorem covers {hi lo : Nat} (hh : hi < 256) (hl : lo < 256)",
                  "    (six : pop8 hi + pop8 lo = 6) (h : localOK limits (256*hi+lo) = true) :",
                  "    ∃ i ∈ ids, maskOf i = 256*hi+lo := by",
                  "  have mem := complete pool_checked limits hh hl six h",
                  "  rw [catalogued] at mem",
                  "  exact List.mem_map.mp mem", f"end OuterPositive{v:02}"]
        (work / f"OuterPositive{v:02}.lean").write_text("\n".join(steps)+"\n",encoding="utf8")
    return widths


def run():
    caps = restrict(1300, 680, concurrent_jobs=1)
    print("local resources", caps, flush=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env.pop("ORX_RUN_ID", None)
    subprocess.run([sys.executable, "baseline.py"], env=env, cwd=ROOT, check=True)
    out = FILES / "eight-cycle-positive-coverage" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    lean = Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe"
    reports = []
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        env["LEAN_PATH"] = str(work)
        widths = prepare(work)
        for f in work.glob("*.lean"):
            shutil.copyfile(f,out/f.name)
        def compile_module(module, secs=150):
            check_pressure()
            log = out / (module+".log")
            with log.open("wb") as stream:
                start = time.monotonic()
                with subprocess.Popen([lean,"-j1","-o",module+".olean",module+".lean"],
                                      cwd=work,env=env,stdout=stream,stderr=subprocess.STDOUT) as proc:
                    try:
                        while proc.poll() is None:
                            check_pressure()
                            if time.monotonic()-start > secs:
                                raise TimeoutError(module)
                            time.sleep(.2)
                    finally:
                        if proc.poll() is None:
                            proc.kill()
                    if proc.wait():
                        raise RuntimeError(f"{module}: {log.read_bytes()[:480]!r}")
            if b"sorryAx" in log.read_bytes() or b"Lean.ofReduceBool" in log.read_bytes():
                raise ValueError(f"Unexpected dependency in {module}")
        for module in ("OuterRowCoverage","OuterBytePool","ArchivedEightCycleLeaf"):
            compile_module(module)
        for v in sorted(widths,key=widths.get):
            module = f"OuterPositive{v:02}"
            compile_module(module)
            check = f"Inspect{v:02}"
            (work/(check+".lean")).write_text(f"import {module}\n#print axioms {module}.covers\n#print axioms {module}.archive_clause\n", encoding="utf8")
            compile_module(check)
            reports.append(dict(vertex=v,selectors=widths[v]))
            (out/"result.json").write_text(json.dumps(dict(resources=caps, rows=reports),indent=2),encoding="utf8")
            print("::orx:: "+json.dumps(dict(phase="rows",step=len(reports),of=16,
                                             m=dict(verified_positive_rows=len(reports),
                                                    verified_selectors=sum(r["selectors"] for r in reports)))),flush=True)
    print("independently imported rows and selectors",len(reports),sum(widths.values()),flush=True)
