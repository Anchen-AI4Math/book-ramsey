"""Check the graph-level common-red bound on blue spines of the C8 branch."""
import hashlib
import json
import os
from itertools import combinations
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

from exact.local_driver import check_pressure, restrict
from verification.eight_cycle_kernel_leaf import ARCHIVE, ROOT


PINS = {
    "LeapsInBounds/Proofs/BookRamseyCover.lean": "cf1cbaab4361d05f232cac07ae3b5cad7bd300fc713540be2367573e25fa05de",
    "LeapsInBounds/Proofs/BookRamseyPageCaps.lean": "819eb9745a4dd1617e4b5e255f3fdb4cbf4d63dbe16b1e8765a72a258cc48c33",
    "LeapsInBounds/Statements/BookRamsey.lean": "87cf3ad22d72aa0a2a4a6662fce2a87c7df1beddf9c5410cf60147b286d3890f",
    "lake-manifest.json": "fa93cca2cbdcc57897103dfcf079bea3ff922a4e521ea40489f172d3e4e12112",
}
THEOREMS = ["blue_spine_balance", "blue_degree_nine", "common_red_cap",
            "ring_exterior_partition", "ring_exterior_cap"]


def small_controls():
    pairs = list(combinations(range(5), 2))
    tested = 0
    for mask in range(1 << len(pairs)):
        red = [set() for _ in range(5)]
        for j, (u, v) in enumerate(pairs):
            if (mask >> j) & 1:
                red[u].add(v)
                red[v].add(u)
        for u, v in pairs:
            if v in red[u]:
                continue
            blue_pages = sum(w not in red[u] and w not in red[v] for w in range(5) if w not in (u,v))
            red_pages = sum(w in red[u] and w in red[v] for w in range(5))
            if blue_pages+len(red[u])+len(red[v])+2 != 5+red_pages:
                raise ValueError((mask,u,v))
            tested += 1
    assert tested == 5120
    return tested


def platform_paths():
    standard = ROOT.parent / "chat_ef3fdd0b-f47d-40b7-be3a-88a82b1bc617" / "lean"
    # Experiment snapshots live under local-runs; their platform is in the project worktrees.
    if not standard.is_dir():
        standard = ARCHIVE.parents[1] / "worktrees/9b55c058-c898-4a65-8c70-eac2086b68f8/chat_ef3fdd0b-f47d-40b7-be3a-88a82b1bc617/lean"
    base = Path(os.environ.get("RAMSEY_PLATFORM_LEAN", str(standard)))
    for rel, digest in PINS.items():
        if hashlib.sha256((base/rel).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected platform input {rel}")
    subdir = Path(".lake/build/lib/lean")
    return [base/subdir, *sorted((base/".lake/packages").glob("*/.lake/build/lib/lean"))]


def run_proof(modules, namespace, theorems, artifact_name, label_examples=(), *, concurrent_jobs=2):
    caps = restrict(2100,1450,concurrent_jobs=concurrent_jobs)
    print("local resources", caps, flush=True)
    env = os.environ.copy()
    env.pop("ORX_RUN_ID", None)
    subprocess.run([sys.executable,"baseline.py"], cwd=ROOT, env=env, check=True)
    counts = small_controls()
    print("::orx:: "+json.dumps(dict(phase="controls",step=1,of=1,m=dict(blue_spines=counts))),flush=True)
    libs=platform_paths()
    out=ARCHIVE/artifact_name/os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True,exist_ok=False)
    lean=Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe"
    with tempfile.TemporaryDirectory() as td:
        work=Path(td)
        for module in modules:
            src=ROOT/"verification/lean"/(module+".lean")
            shutil.copyfile(src, out/src.name)
            shutil.copyfile(src, work/src.name)
        check=work/"Inspect.lean"
        check.write_text(f"module\nimport {modules[-1]}\nopen {namespace}\n"+"".join(
            f"#print axioms {namespace}.{t}\n" for t in theorems)+"\n".join(label_examples)+"\n",encoding="utf8")
        shutil.copyfile(check, out/check.name)
        env.update(LEAN_PATH=os.pathsep.join(map(str,[work,*libs])),LEAN_NUM_THREADS="1")
        stages = [*modules, "Inspect"]
        for step,name in enumerate(stages,1):
            check_pressure()
            log=out/(name+".log")
            with log.open("wb") as stream, subprocess.Popen(
                    [lean,"-j1","-o",name+".olean",name+".lean"], cwd=work,env=env,
                    stdout=stream,stderr=subprocess.STDOUT) as proc:
                deadline=time.monotonic()+110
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
                    raise RuntimeError(f"{name}: {log.read_bytes()[:1000]!r}")
            print("::orx:: "+json.dumps(dict(phase="kernel",step=step,of=len(stages))),flush=True)
        audit=(out/"Inspect.log").read_text(encoding="utf8")
        if not all(f"{namespace}.{name}'" in audit for name in theorems) or any(x in audit for x in ["sorryAx","Lean.ofReduceBool"]):
            raise ValueError("Independent axiom audit failed")
        for module in modules:
            shutil.copyfile(work/(module+".olean"),out/(module+".olean"))
    (out/"report.json").write_text(json.dumps(dict(resources=caps, platform=PINS,
        checked_blue_spines=counts,independently_imported=theorems,label_examples=list(label_examples)),indent=2),encoding="utf8")
    print("::orx:: "+json.dumps(dict(phase="kernel",step=len(stages),of=len(stages),
        m=dict(kernel_theorems=len(theorems),label_controls=len(label_examples)))),flush=True)


def run():
    run_proof(["EightCyclePages"], "LeapsInBounds.Proofs.EightCyclePages", THEOREMS,
              "eight-cycle-platform-pages")

