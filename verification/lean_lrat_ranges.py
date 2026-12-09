"""Run Lean 4.36's native Std LRAT checker on the archived final two intervals."""

import argparse
from filecmp import cmp
from hashlib import file_digest
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import time

from baseline import baseline
from exact.local_driver import check_pressure, free_bytes, RESERVE, restrict


SOURCE = Path(__file__).with_name("lean") / "ReplayRamseyLRAT.lean"
RAMSEY_FILES = Path.home()/".local/share/openresearch/files/book-ramsey/theory-certificates"
CADICAL_RUN = "59f5abab-1292-4203-bcf5-0346389799bf"
PYTHON_REPLAY = "c43077b2-d652-4ca2-bab6-50e84e1c6363"
VERSION = "4.36.0"


def sha(path):
    with path.open("rb") as stream:
        return file_digest(stream,"sha256").hexdigest()


def default_lean():
    elan = Path(os.environ.get("ELAN_HOME",Path.home()/".elan"))
    return elan/"toolchains"/f"leanprover--lean4---v{VERSION}"/"bin"/(
        "lean.exe" if os.name=="nt" else "lean")


def execute(command, env, timeout=60):
    check_pressure()
    started = time.monotonic()
    min_free = free_bytes()
    with subprocess.Popen(list(map(str,command)), env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, encoding="utf8", errors="replace") as child:
        while True:
            try:
                text,_ = child.communicate(timeout=0.5)
                break
            except subprocess.TimeoutExpired:
                min_free = min(min_free,free_bytes())
                elapsed = time.monotonic() - started
                if min_free < RESERVE or elapsed >= timeout:
                    child.kill()
                    child.communicate()
                    if min_free < RESERVE:
                        raise RuntimeError(f"Lean stopped after {elapsed:.1f}s with {min_free//(1<<20)} MiB "
                                           f"available, below the {RESERVE//(1<<20)} MiB reserve")
                    raise RuntimeError(f"Lean reached its {timeout}s per-module time limit")
        return child.returncode,text.strip(),round(time.monotonic()-started,3),min_free//(1<<20)


def make_checker(lean, tmp, out, env, required_version=VERSION):
    if not lean.is_file():
        raise FileNotFoundError(f"Local Lean {required_version} executable missing at {lean}")
    leanc = lean.with_name("leanc" + lean.suffix)
    rc,version,_,_ = execute([lean,"--version"],env)
    if rc or f"version {required_version}," not in version:
        raise ValueError(f"Unexpected Lean version: {version}")
    generated = tmp/"ReplayRamseyLRAT.c"
    checker = tmp/("ReplayRamseyLRAT.exe" if os.name=="nt" else "ReplayRamseyLRAT")
    rc,elaboration,_,_ = execute([lean,"-j1","-c",generated,SOURCE.resolve()],env)
    (out/"lean-elaboration.txt").write_text(elaboration+"\n",encoding="utf8")
    if rc or "RamseyReplay.accepted_implies_unsat" not in elaboration:
        raise RuntimeError(f"Lean driver did not elaborate: {elaboration}")
    rc,link,_,_ = execute([leanc,"-O1","-o",checker,generated],env)
    if rc:
        raise RuntimeError(f"Lean driver did not link: {link}")
    return checker,{"lean_version":version,"lean_sha256":sha(lean),"leanc_sha256":sha(leanc),
                    "driver_sha256":sha(SOURCE),"generated_c_sha256":sha(generated),
                    "soundness_theorem":"Std.Tactic.BVDecide.LRAT.check_sound","axioms":elaboration}


def controls(tmp, checker, env):
    a = b"p cnf 1 2\n1 0\n-1 0\n"
    good = bytes([97,6,0,2,4,0])  # Empty clause 3, unit hints 1,2.
    two = b"p cnf 2 3\n-1 2 0\n1 0\n-2 0\n"
    examples = [
        ("opposed-units",a,good,0),
        ("signed-two-variable-chain",two,bytes([97,8,0,4,2,6,0]),0),
        ("satisfiable-pair",b"p cnf 2 2\n1 0\n-2 0\n",good,2),
        ("missing-conflict-hint",a,bytes([97,6,0,2,0]),2),
        ("truncated-varint",a,bytes([97,6,0,2,128]),3),
    ]
    records = []
    cnf,proof,back = (tmp/name for name in ("control.cnf","control.lrat","control-roundtrip.cnf"))
    for label,formula,trace,expected in examples:
        cnf.write_bytes(formula)
        proof.write_bytes(trace)
        rc,result,_,_ = execute([checker,cnf,proof,back],env)
        if rc!=expected or not cmp(cnf,back,shallow=False):
            raise ValueError(f"Lean control failed: {label}: {rc} {result}")
        prefix = {0:"LRAT_RESULT true ",2:"LRAT_RESULT false ",3:"LRAT_PARSE_ERROR "}
        if not result.startswith(prefix[expected]):
            raise ValueError(f"Unexpected control output for {label}: {result}")
        records.append({"case":label,"exit_code":rc,"output":result})
    return records


def check_interval(info, folder, tmp, checker, env):
    lo,hi = info["range"]
    case = folder/f"count-{lo:02d}-{hi:02d}"
    cnf,proof = case/"formula.cnf",case/"proof.lrat"
    if (sha(cnf),sha(proof))!=(info["cnf_sha256"],info["proof_sha256"]):
        raise ValueError("Archived proof inputs differ from the independent formula reconstruction")
    if proof.stat().st_size>64<<20:
        raise ValueError("Archived proof exceeds the 64 MiB cap")
    back = tmp/f"roundtrip-{lo}-{hi}.cnf"
    rc,output,seconds,min_free = execute([checker,cnf,proof,back],env)
    expected = f"LRAT_RESULT true {info['variables']} {info['clauses']} {info['steps']} 1"
    if rc!=0 or output!=expected:
        raise ValueError(f"Lean rejected {lo}..{hi} or reported different counts: {rc} {output}")
    if not cmp(cnf,back,shallow=False):
        raise ValueError(f"Lean DIMACS round trip changed {lo}..{hi}")
    return {"range":[lo,hi],"lean_result":True,"additions":info["steps"],"empty_clauses":1,
            "variables":info["variables"],"clauses":info["clauses"],"proof_bytes":proof.stat().st_size,
            "cnf_sha256":sha(cnf),"lean_dimacs_sha256":sha(back),"proof_sha256":sha(proof),
            "seconds":seconds,"minimum_available_mib":min_free}


def audit(data,out,lean):
    limits = restrict(memory_mib=1024,minimum_mib=480)
    print("local caps",json.dumps(limits),flush=True)
    out.mkdir(parents=True,exist_ok=False)
    shutil.copyfile(SOURCE,out/SOURCE.name)
    shutil.copyfile(SOURCE.with_name("README-final-ranges.md"),out/"README.md")
    proof_folder = data/"all-ten-pages"/CADICAL_RUN
    audit_file = data/"final-ten-range-audit"/PYTHON_REPLAY/"audit.json"
    inputs = json.loads(audit_file.read_bytes())["final"]
    if [r["range"] for r in inputs] != [[10,12],[13,15]]:
        raise ValueError("The independent run does not cover exactly the two final leaves")
    env = dict(os.environ,LEAN_NUM_THREADS="1")
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH","")
    print("::orx:: "+json.dumps({"phase":"verify","step":0,"of":1}),flush=True)
    print("1024 five-vertex colourings and K11,11",baseline(),flush=True)
    with TemporaryDirectory() as wd:
        tmp=Path(wd)
        checker,build=make_checker(lean,tmp,out,env)
        samples=controls(tmp,checker,env)
        manifest={"build":build,"resource_limits":limits,"controls":samples,"formula_audit":PYTHON_REPLAY,
                  "formula_audit_sha256":sha(audit_file),"intervals":[]}
        (out/"controls.json").write_text(json.dumps(manifest,indent=2),encoding="utf8")
        print(build["lean_version"],"positive controls 2, negative controls 3",flush=True)
        print("::orx:: "+json.dumps({"phase":"verify","step":1,"of":1}),flush=True)
        for step,info in enumerate(inputs,1):
            record=check_interval(info,proof_folder,tmp,checker,env)
            manifest["intervals"].append(record)
            lo,hi=record["range"]
            (out/f"{lo}-{hi}.json").write_text(json.dumps(record,indent=2),encoding="utf8")
            print("Lean check",json.dumps(record),flush=True)
            print("::orx:: "+json.dumps({"phase":"replay","step":step,"of":2,"m":{
                "lean_accepted":step,"lrat_additions":sum(r["additions"] for r in manifest["intervals"])}}),flush=True)
    fn=out/"manifest.json"
    fn.write_text(json.dumps(manifest,indent=2),encoding="utf8")
    print("Verified both final interval formulas with Lean Std LRAT; manifest SHA-256",sha(fn),flush=True)


def run():
    data=RAMSEY_FILES
    audit(data,data/"lean-final-ten-ranges"/os.environ["ORX_RUN_ID"],default_lean())


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    parser.add_argument("new_output",type=Path)
    parser.add_argument("--lean",type=Path,default=default_lean())
    opts=parser.parse_args()
    audit(opts.archive,opts.new_output,opts.lean.resolve())
