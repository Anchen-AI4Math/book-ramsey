"""Check the complete mixed-spine domains consumed by the archived row tree."""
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
from verification.eight_cycle_row_tree import build as build_tree
from verification.positive_eight_cycle_rows import MASKS, row_constraints


HEADER = ["module"]
PUBLIC = ["@[expose] public section", "open OuterRowCoverage PackedOuterCoverage",
          "set_option Elab.async false", "set_option maxRecDepth 16000",
          "set_option maxHeartbeats 4000000"]


def emit(out, name, imports, lines):
    source = HEADER + ["public import "+dep for dep in imports] + PUBLIC + lines
    (out/(name+".lean")).write_text("\n".join(source)+"\n", encoding="utf8")
    return name


def combine(prefix, test, refs):
    return [f"theorem {prefix}_all {{x : Nat}} (hx : x < 256) : {test} x = true := by",
            "  apply byByteBlock _ _ hx", "  intro b hb", "  match b with",
            *[f"  | {b} => exact {ref}" for b,ref in enumerate(refs)], "  | n+16 => omega"]


def blocks(test):
    return [f"theorem b{b} : (List.range' {16*b} 16).all {test} = true := by decide +kernel"
            for b in range(16)]


def band(out, m):
    name = f"Band{m:03}"
    words = [sum(1<<x for x in range(256) if (x&m).bit_count()==k) for k in range(9)]
    lines = [f"namespace {name}", f"def data : Bands := ⟨{m}, {words}⟩",
             "def cell (x : Nat) := (exactWord data (cost data x)).testBit x",
             *blocks("cell"), *combine("b","cell",[f"b{i}" for i in range(16)]),
             "theorem verified : Certified data := fun _ h => b_all h", f"end {name}"]
    return emit(out,name,["PackedOuterCoverage"],lines)


def build(out):
    tree = build_tree(out)
    groups = list((LEAF.parent/"catalogue/designs-02.bin").read_bytes()[1:17])
    assert row_constraints(groups,13) == row_constraints(groups,14)
    modules = ["OuterRowCoverage","PackedOuterCoverage","RowSearchTree","ArchivedRowTree","MixedRow"]
    for name in ["OuterRowCoverage","PackedOuterCoverage","MixedRow"]:
        shutil.copyfile(ROOT/"verification/lean"/(name+".lean"), out/(name+".lean"))
    cuts = {}
    for v in [1,13]:
        forbid, upper = row_constraints(groups,v)
        cuts[v] = [(forbid,0),*upper]
    masks = sorted({255, *(m&255 for row in cuts.values() for m,_ in row)})
    modules += [band(out,m) for m in masks]
    name = "ByteCountBridge"
    modules.append(emit(out,name,["Band255","MixedRow"],
        [f"namespace {name}", "def test (x : Nat) : Bool :=",
         "  (pop8 x == MixedRow.countByte x) && (cost Band255.data x == MixedRow.countByte x)",
         *blocks("test"),*combine("b","test",[f"b{i}" for i in range(16)]),
         "theorem pop {x : Nat} (h : x < 256) : pop8 x = MixedRow.countByte x :=",
         "  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (b_all h)).1",
         "theorem full {x : Nat} (h : x < 256) : cost Band255.data x = MixedRow.countByte x :=",
         "  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (b_all h)).2", f"end {name}"]))
    for v, constraints in cuts.items():
        name = f"Pivot{v}"
        imports = sorted({f"Band{m&255:03}" for m,_ in constraints}) + ["ByteCountBridge"]
        allowed = [m for m in MASKS if all((m&c).bit_count()<=k for c,k in constraints)]
        assert len(allowed)==tree["domains"][v]
        groups_by_high = {}
        for mask in allowed:
            groups_by_high.setdefault(mask//256,[]).append(mask%256)
        lines = [f"namespace {name}", "def cuts : List Cut := ["+", ".join(
            f"⟨Band{m&255:03}.data, {m//256}, {k}⟩" for m,k in constraints)+"]",
            "def expected : Nat → List Nat", *[f"  | {j} => {lows}" for j,lows in groups_by_high.items()],
            "  | _ => []",f"def cell := checkedDomain Band255.data cuts (ArchivedRowTree.dom {v}) expected",
            f"theorem specs : cuts.map MixedRow.spec = MixedRow.bounds {v} := by decide +kernel",
            "theorem table : ∀ c ∈ cuts, Certified c.low := by", "  intro c hc",
            "  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc",
            "  rcases hc with "+" | ".join(["rfl"]*len(constraints)),
            *[f"  · exact Band{m&255:03}.verified" for m,_ in constraints],f"end {name}"]
        modules.append(emit(out,name,imports,lines))
        parts=[]
        for b, claim in enumerate(blocks(name+".cell")):
            sub = f"{name}Slice{b:02}"
            parts.append(emit(out,sub,[name],[f"namespace {sub}",claim,f"end {sub}"]))
        modules += parts
        lines = [f"namespace {name}",*combine("mask","cell",[f"{part}.b{b}" for b,part in enumerate(parts)]),
                 f"theorem coverage {{m : Nat}} (h : MixedRow.Admissible {v} m) : m ∈ ArchivedRowTree.dom {v} := by",
                 "  obtain ⟨bound,six,legal⟩ := h",
                 "  have hh : m/256 < 256 := by omega","  have hl : m%256 < 256 := by omega",
                 "  have sum6 : pop8 (m/256) + cost Band255.data (m%256) = 6 := by",
                 "    rwa [ByteCountBridge.pop hh, ByteCountBridge.full hl]",
                 "  have fits (c : Cut) (hc : c ∈ cuts) : Legal c (m/256) (m%256) := by",
                 "    have hs := List.mem_map_of_mem (f := MixedRow.spec) hc", "    rw [specs] at hs",
                 "    have cap := legal _ hs","    unfold Legal cost",
                 "    have highBound : ((m/256) &&& c.high) < 256 := Nat.lt_of_le_of_lt Nat.and_le_left hh",
                 "    have lowBound : ((m%256) &&& c.low.mask) < 256 := Nat.lt_of_le_of_lt Nat.and_le_left hl",
                 "    rw [ByteCountBridge.pop highBound, ByteCountBridge.pop lowBound]",
                 "    simpa only [MixedRow.within, MixedRow.spec, Nat.add_comm] using cap",
                 "  have has := domain_of_check (expected := expected) Band255.verified table",
                 "    (fun _ h => mask_all h) hh hl sum6 fits",
                 "  simpa only [Nat.div_add_mod] using has",f"end {name}"]
        modules.append(emit(out,name+"Proof",parts,lines))
    lines = ["namespace ThreePivots","open ArchivedRowTree MixedRow",
             "theorem same_bounds : bounds 14 = bounds 13 := by decide +kernel",
             "theorem cover14 {m : Nat} (h : Admissible 14 m) : m ∈ dom 14 := by",
             "  change m ∈ dom 13", "  apply Pivot13.coverage", "  unfold Admissible at h ⊢",
             "  rwa [same_bounds] at h",
             "theorem excludes (a : Nat → Nat) (h : ∀ v ∈ vs, Admissible v (a v))",
             "    (paired : ∀ v ∈ vs, ∀ u ∈ vs, ok v (a v) u (a u) = true) : False := by",
             "  apply ArchivedRowTree.excludes a _ paired", "  intro v hv",
             "  have good := h v hv","  simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at hv",
             "  rcases hv with rfl | rfl | rfl",
             "  · exact Pivot1.coverage good","  · exact Pivot13.coverage good","  · exact cover14 good",
             "end ThreePivots"]
    modules.append(emit(out,"ThreePivots",["Pivot1Proof","Pivot13Proof"],lines))
    names = ["Pivot1.coverage","Pivot13.coverage","ThreePivots.cover14","ThreePivots.excludes"]
    modules.append(emit(out,"InspectDomains",["ThreePivots"],["#print axioms "+n for n in names]))
    return modules,names


def run():
    caps = restrict(1100,640)
    print("local resources",caps,flush=True)
    env = os.environ.copy()
    env.pop("ORX_RUN_ID",None)
    subprocess.run([sys.executable,"baseline.py"],cwd=ROOT,env=env,check=True)
    out = ARCHIVE/"eight-cycle-tree-domains"/os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True,exist_ok=False)
    modules, names = build(out)
    lean=Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe"
    with tempfile.TemporaryDirectory() as td:
        work=Path(td)
        for index,name in enumerate(modules,1):
            check_pressure()
            shutil.copyfile(out/(name+".lean"),work/(name+".lean"))
            log=out/(name+".log")
            with log.open("wb") as stream, subprocess.Popen(
                    [lean,"-j1","-o",name+".olean",name+".lean"],cwd=work,
                    env=dict(env,LEAN_PATH=td,LEAN_NUM_THREADS="1"),stdout=stream,stderr=subprocess.STDOUT) as proc:
                deadline=time.monotonic()+65
                try:
                    while proc.poll() is None:
                        check_pressure()
                        if time.monotonic()>deadline:
                            raise TimeoutError(name)
                        time.sleep(.2)
                finally:
                    if proc.poll() is None:
                        proc.kill()
                if proc.wait():
                    raise RuntimeError(f"{name}: {log.read_bytes()[:500]!r}")
            print("::orx:: "+json.dumps(dict(phase="kernel",step=index,of=len(modules),
                  m=dict(modules_checked=index))),flush=True)
        audit=(out/"InspectDomains.log").read_text(encoding="utf8")
        if not all(name in audit for name in names) or "sorryAx" in audit or "Lean.ofReduceBool" in audit:
            raise ValueError("Kernel import missing or unexpected axiom")
    (out/"result.json").write_text(json.dumps(dict(resources=caps,domains=[2,67,67],
        imported=names, modules=modules),indent=2),encoding="utf8")
    print("::orx:: "+json.dumps(dict(phase="kernel",step=len(modules),of=len(modules),
          m=dict(pivots_covered=3,distinct_domains=2))),flush=True)

