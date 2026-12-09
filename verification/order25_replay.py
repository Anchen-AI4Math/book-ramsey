"""Offline replay for the extracted order-25 evidence package (Python 3.11+)."""
import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
STAGES = ("hashes","witness","degree","nine","roots","ten")
NINE = "29f979ab-84fc-4aaf-b0b4-099c5cbdbc73"
ROOTS = "51fe3b84-7eea-4703-98f9-5ae91ee5df15"
TEN = "59f5abab-1292-4203-bcf5-0346389799bf"


def read(path):
    return json.loads(path.read_bytes())


def hashed(path):
    with path.open("rb") as stream:
        return file_digest(stream,"sha256").hexdigest()


def run(stage):
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    index = read(HERE/"inventory.json")
    evidence = HERE/"evidence"
    certificates = evidence/"theory-certificates"
    environment = os.environ.copy()
    environment.pop("ORX_RUN_ID",None)
    environment.pop("PYTHONOPTIMIZE",None)
    environment.pop("PYTHONPATH",None)
    environment.update(PYTHONDONTWRITEBYTECODE="1", OMP_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1")
    def invoke(snapshot,*args):
        subprocess.run([sys.executable,*map(str,args)],cwd=HERE/"source"/snapshot,env=environment,check=True)
    if stage=="hashes":
        for name,row in index["files"].items():
            p = HERE/name
            if p.stat().st_size!=row["bytes"] or hashed(p)!=row["sha256"]:
                raise ValueError(f"Evidence checksum mismatch for {name}")
        print("verified files",len(index["files"]),flush=True)
    elif stage=="witness":
        invoke("degree","-c","from baseline import baseline; print(baseline())")
        invoke("degree","verifier.py","certificates/seed24.json","--red","3","--blue","10")
    elif stage=="degree":
        invoke("degree","-c","from verification.check_profiles import run; run()")
        invoke("degree","-m","theory.replay_profiles","theory/profile-certificates")
        invoke("degree","verification/check_dual.py",*(f"certificates/minimum-degree/{d}.json" for d in (3,4,5,6,10)))
    elif stage=="nine":
        with TemporaryDirectory() as tmp:
            target = Path(tmp)/"report"
            invoke("nine","-c","import sys; from pathlib import Path; from exact.maximum_nine import audit;"
                   "audit(Path(sys.argv[1]),Path(sys.argv[2]))",evidence,target)
            original = evidence/"maximum-nine-audit"/NINE
            reports = []
            for directory in (original,target):
                summary = read(directory/"coverage.json")
                hashes = summary.pop("detail_sha256")
                assert set(hashes)=={"109","110","111","112"}
                assert all(hashed(directory/(n+".json"))==sha for n,sha in hashes.items())
                reports.append(summary)
            assert reports[0]==reports[1]
            # The original byte hashes remain checked, but the comparison also works on LF hosts.
            assert all(read(target/f"{n}.json")==read(original/f"{n}.json") for n in range(109,113))
    elif stage=="roots":
        with TemporaryDirectory() as tmp:
            target = Path(tmp)/"report"
            invoke("roots","-c","import sys; from pathlib import Path;"
                   "from verification.audit_flexible_ten import verify_catalogue;"
                   "verify_catalogue(Path(sys.argv[1]),Path(sys.argv[2]))",certificates,target)
            assert read(target/"audit.json")==read(certificates/"flexible-root-audit"/ROOTS/"audit.json")
    elif stage=="ten":
        invoke("ten","-m","theory.all_ten_pages",certificates/"all-ten-pages"/TEN)
        merged = read(certificates/"all-ten-pages"/TEN/"combined-coverage.json")
        assert merged["open_counts"]==[] and merged["excluded_counts"]==list(range(1,26))
        with TemporaryDirectory() as tmp:
            output = Path(tmp)/"independent"
            invoke("ten-independent","-c","import sys; from pathlib import Path;"
                   "from verification.audit_last_ten_ranges import audit;"
                   "audit(Path(sys.argv[1]),Path(sys.argv[2]))",certificates,output)
            original = certificates/"final-ten-range-audit/c43077b2-d652-4ca2-bab6-50e84e1c6363/audit.json"
            assert read(output/"audit.json")==read(original)
        print("checked six LRAT refutations",merged["lrat_additions"],flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage",choices=(*STAGES,"all"))
    choice=parser.parse_args().stage
    # A standalone invocation owns the limit for its entire descendant process tree.
    sys.path.insert(0,str(HERE/"source"/"nine"))
    from exact.local_driver import restrict
    print("offline replay resources",restrict(600,300),flush=True)
    for item in STAGES if choice=="all" else (choice,):
        print("stage",item,flush=True)
        run(item)
