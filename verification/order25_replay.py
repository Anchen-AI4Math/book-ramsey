"""Offline replay for the extracted order-25 evidence package (Python 3.11+)."""
import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import uuid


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
            invoke("nine","-m","exact.maximum_nine","--root",evidence,"--out",target)
            assert read(target/"coverage.json")==read(evidence/"maximum-nine-audit"/NINE/"coverage.json")
    elif stage=="roots":
        # This historical checker writes a report beneath DATA/flexible-root-audit.
        # Use a new directory in the extracted working copy and compare that report to the archive.
        environment["ORX_RUN_ID"] = "offline-"+uuid.uuid4().hex
        invoke("roots","-c","import sys; from pathlib import Path; from verification import audit_flexible_ten as a;"
               "a.DATA=Path(sys.argv[1]); a.audit()",certificates)
        directory = certificates/"flexible-root-audit"
        assert read(directory/environment["ORX_RUN_ID"]/"audit.json")==read(directory/ROOTS/"audit.json")
    elif stage=="ten":
        invoke("ten","-m","theory.all_ten_pages",certificates/"all-ten-pages"/TEN)
        merged = read(certificates/"all-ten-pages"/TEN/"combined-coverage.json")
        assert merged["open_counts"]==[] and merged["excluded_counts"]==list(range(1,26))
        with TemporaryDirectory() as tmp:
            output = Path(tmp)/"independent"
            invoke("ten-independent","-m","verification.audit_last_ten_ranges",certificates,output)
            original = certificates/"final-ten-range-audit/c43077b2-d652-4ca2-bab6-50e84e1c6363/audit.json"
            assert read(output/"audit.json")==read(original)
        print("checked six LRAT refutations",merged["lrat_additions"],flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage",choices=(*STAGES,"all"))
    choice=parser.parse_args().stage
    for item in STAGES if choice=="all" else (choice,):
        print("stage",item,flush=True)
        run(item)
