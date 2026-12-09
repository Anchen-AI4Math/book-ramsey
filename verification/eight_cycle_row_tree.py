"""Reconstruct the three archived C8 pivots and kernel-check the row search."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

from exact.local_driver import check_pressure, restrict
from verification.eight_cycle_kernel_leaf import ARCHIVE, LEAF, ROOT
from verification.positive_eight_cycle_rows import MASKS, row_constraints


PINS = {
    "trees.bin": "20fdea75ed023fadb6b7450e6dfe6a5a406b9277ad59010c175dacc7ea2f3abd",
    "cases.tsv": "7f8b776fa965c95a4faad9c55b03831d58b6008e452cf8ba00022444630d73fb",
    "catalogue/designs-02.bin": "7a78b3baccd6c0ee6df1269c1a7b01219fa573b9a8ca2a47a28a2c6f51b67135",
}


def build(out):
    files = {name: (LEAF.parent / name).read_bytes() for name in PINS}
    for name, blob in files.items():
        if hashlib.sha256(blob).hexdigest() != PINS[name]:
            raise ValueError(f"Changed archive: {name}")
    e, index, weight, status, size, offset = map(int, files["cases.tsv"].splitlines()[0].split())
    pivots = list(files["trees.bin"][offset:offset+size])
    design = files["catalogue/designs-02.bin"][:17]
    if (e, index, weight, status, size, offset) != (2, 0, design[0], 0, 3, 0) or pivots != [1,13,14]:
        raise ValueError("Wrong tree")
    groups = list(design[1:])
    domains = {}
    for v in pivots:
        forbid, bounds = row_constraints(groups, v)
        domains[v] = [m for m in MASKS if not m & forbid
                      and all((m & col).bit_count() <= cap for col, cap in bounds)]
    root, left, right = pivots
    first, second = domains[root]
    def compatible(v, r, u, s):
        red = r >> u & 1
        common = (r & s).bit_count() + (groups[v] & groups[u]).bit_count()
        return red == (s >> v & 1) and common <= (2 if red else 4)
    assert all(not compatible(v, r, root, s) for v, s in [(left, first), (right, second)]
               for r in domains[v])
    lines = ["module", "public import RowSearchTree", "@[expose] public section",
             "open RowSearchTree", "namespace ArchivedRowTree", "set_option Elab.async false",
             "set_option maxRecDepth 12000", "set_option maxHeartbeats 2000000",
             f"def vs : List Nat := {pivots}", f"def groups : List Nat := {groups}",
             "def common (n x y : Nat) := (List.range n).countP (fun i => x.testBit i && y.testBit i)",
             "def ok (v r u s : Nat) : Bool := if v == u then true else",
             "  (r.testBit u == s.testBit v) && decide (common 16 r s +",
             "    common 8 (groups[v]?.getD 0) (groups[u]?.getD 0) ≤ (if r.testBit u then 2 else 4))"]
    batches = {}
    for v in [left, right]:
        batches[v] = []
        for j in range(0, len(domains[v]), 8):
            name = f"rows{v}_{j}"
            batches[v].append(name)
            lines.append(f"def {name} : List Nat := {domains[v][j:j+8]}")
    lines.append("def dom : Domain")
    lines.append(f"  | {root} => {domains[root]}")
    for v in [left, right]:
        lines.append(f"  | {v} => " + " ++ ".join(batches[v]))
    lines.append("  | _ => []")
    for v, s in [(left, first), (right, second)]:
        prior = f"[({root},{s})]"
        pred = f"keep{v}"
        lines.append(f"def {pred} (r : Nat) := ({prior} : History).all (fun e => ok {v} r e.1 e.2)")
        for name in batches[v]:
            lines.append(f"theorem empty_{name} : {name}.filter {pred} = [] := by decide +kernel")
        lines.extend([f"theorem dead{v} : options dom ok {prior} {v} = [] := by",
                      "  change (" + " ++ ".join(batches[v]) + f").filter {pred} = []",
                      "  simp only [List.filter_append, " + ", ".join("empty_"+b for b in batches[v]) + ", List.nil_append]",
                      f"theorem child{v} (tail : List Nat) : read vs dom ok 1 {prior} ({v}::tail) = some tail := by",
                      f"  change (options dom ok {prior} {v}).foldlM",
                      f"    (fun t r => read vs dom ok 0 (({v},r)::{prior}) t) tail = some tail",
                      f"  rw [dead{v}]", "  rfl"])
    lines.extend([f"theorem rootStep (tail : List Nat) : read vs dom ok 2 [] ({root}::tail) =",
                  f"    ({domains[root]} : List Nat).foldlM (fun t r => read vs dom ok 1 [({root},r)] t) tail := rfl",
                  f"theorem archived_tree : read vs dom ok 2 [] {pivots} = some [] := by",
                  f"  rw [rootStep]", f"  simp [List.foldlM, child{left}, child{right}]",
                  f"theorem truncated : read vs dom ok 2 [] [{root},{left}] = none := by",
                  f"  rw [rootStep]", f"  simp [List.foldlM, child{left}] <;> rfl",
                  "theorem excludes (a : Nat → Nat) (listed : ∀ v ∈ vs, a v ∈ dom v)",
                  "    (consistent : ∀ v ∈ vs, ∀ u ∈ vs, ok v (a v) u (a u) = true) : False := by",
                  f"  have h := read_sound listed consistent 2 [] (by intro e he; simp at he) {pivots}",
                  "  rw [archived_tree] at h", "  contradiction", "end ArchivedRowTree"])
    (out/"ArchivedRowTree.lean").write_text("\n".join(lines)+"\n", encoding="utf8")
    shutil.copyfile(ROOT/"verification/lean/RowSearchTree.lean", out/"RowSearchTree.lean")
    return dict(pivots=pivots, domains={v: len(d) for v,d in domains.items()},
                root_rows=domains[root], hashes=PINS)


def compile_modules(out, lean):
    names = ["RowSearchTree.actual_option", "RowSearchTree.read_sound", "ArchivedRowTree.archived_tree",
             "ArchivedRowTree.truncated", "ArchivedRowTree.excludes"]
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        for module in ["RowSearchTree","ArchivedRowTree"]:
            shutil.copyfile(out/(module+".lean"), work/(module+".lean"))
        (work/"Inspect.lean").write_text("import ArchivedRowTree\n"+"".join(
            f"#print axioms {n}\n" for n in names), encoding="utf8")
        for module in ["RowSearchTree","ArchivedRowTree","Inspect"]:
            check_pressure()
            with (out/(module+".log")).open("wb") as log, subprocess.Popen(
                    [lean, "-j1", "-o", module+".olean", module+".lean"], cwd=work,
                    env=dict(os.environ, LEAN_PATH=td, LEAN_NUM_THREADS="1"),
                    stdout=log, stderr=subprocess.STDOUT) as proc:
                deadline = time.monotonic()+100
                try:
                    while proc.poll() is None:
                        check_pressure()
                        if time.monotonic()>deadline:
                            raise TimeoutError(module)
                        time.sleep(.2)
                finally:
                    if proc.poll() is None:
                        proc.kill()
                if proc.wait():
                    raise RuntimeError(f"{module}: see {out / (module+'.log')}")
        audit=(out/"Inspect.log").read_text(encoding="utf8")
        if not all(name in audit for name in names) or "sorryAx" in audit or "Lean.ofReduceBool" in audit:
            raise ValueError("Independent import failed")
    return names


def run():
    caps = restrict(920, 580)
    print("local resources", caps, flush=True)
    env = os.environ.copy()
    env.pop("ORX_RUN_ID", None)
    subprocess.run([sys.executable,"baseline.py"],cwd=ROOT,env=env,check=True)
    out = ARCHIVE/"eight-cycle-row-trees"/os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True,exist_ok=False)
    report = build(out)
    print("archived tree", report, flush=True)
    print('::orx:: {"phase":"tree","step":1,"of":1}',flush=True)
    lean=Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe"
    report["independently_imported"] = compile_modules(out,lean)
    (out/"result.json").write_text(json.dumps(report,indent=2),encoding="utf8")
    print('::orx:: {"phase":"kernel","step":1,"of":1,"m":{"trees_checked":1,"pivots_checked":3,"kernel_theorems":5}}',flush=True)

