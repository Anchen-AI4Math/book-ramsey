"""Exercise the documented command against the exact delivered ZIP, byte for byte."""
from hashlib import file_digest
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from exact.local_driver import check_pressure, restrict


SOURCE_RUN = "17256800-644d-47f6-a634-a761c9b3ffe5"
SHA256 = "7f6294c9e2c3ef6b21c82b8e2aaac8c21569958962fb7ba6eb417e7abf957ca5"
STAGES = ["hashes","witness","degree","nine","roots","ten"]


def extract(source, target):
    print("unpack limits",restrict(240,80),flush=True)
    with source.open("rb") as stream:
        if file_digest(stream,"sha256").hexdigest()!=SHA256:
            raise ValueError("Input archive differs from the delivered ZIP")
    with ZipFile(source) as package:
        members = package.infolist()
        if len(members)!=685 or len({m.filename for m in members})!=len(members):
            raise ValueError("Unexpected member inventory")
        for member in members:
            check_pressure()
            destination = (target/member.filename).resolve()
            if not destination.is_relative_to(target):
                raise ValueError(f"Out-of-tree member {member.filename}")
            package.extract(member,target)


def run():
    archive_root = Path.home()/".local/share/openresearch/files/book-ramsey/order25-reproduction"
    source = archive_root/SOURCE_RUN/"order25-evidence.zip"
    report = archive_root/os.environ["ORX_RUN_ID"]
    report.mkdir(parents=True,exist_ok=False)
    outcome = dict(source_run=SOURCE_RUN,archive_sha256=SHA256,command=["python","replay.py","all"],
                   stages=[],exit_code=None)
    def save():
        (report/"result.json").write_text(json.dumps(outcome,indent=2),encoding="utf-8")
    def complete(stage):
        outcome["stages"].append(stage)
        save()
        print("::orx:: "+json.dumps(dict(phase="replay",step=len(outcome["stages"]),of=6,
              m=dict(stages_verified=len(outcome["stages"])))),flush=True)
    save()
    environment=os.environ.copy()
    for name in ("PYTHONPATH","PYTHONOPTIMIZE"):
        environment.pop(name,None)
    environment.update(PYTHONDONTWRITEBYTECODE="1",PYTHONUNBUFFERED="1",OMP_NUM_THREADS="1",
                       OPENBLAS_NUM_THREADS="1",MKL_NUM_THREADS="1")
    with TemporaryDirectory() as temp:
        target=Path(temp).resolve()
        if shutil.disk_usage(target).free<2<<30:
            raise RuntimeError("Extracted replay needs 2 GiB of temporary disk")
        # Sequential workers each own their resource envelope. The controller only relays text.
        subprocess.run([sys.executable,"-m","verification.order25_archive_run",str(source),str(target)],
                       env=environment,check=True)
        print("archive verified",SHA256,flush=True)
        print('::orx:: {"phase":"unpack","step":1,"of":1}',flush=True)
        environment.pop("ORX_RUN_ID",None)
        current=None
        with (report/"console.log").open("w",encoding="utf-8") as log, subprocess.Popen(
                [sys.executable,"replay.py","all"],cwd=target,env=environment,text=True,
                errors="replace",stdout=subprocess.PIPE,stderr=subprocess.STDOUT) as proc:
            for line in proc.stdout:
                log.write(line)
                log.flush()
                if line.startswith("stage ") and line.strip()[6:] in STAGES:
                    if current is not None:
                        complete(current)
                    current=line.strip()[6:]
                    assert current==STAGES[len(outcome["stages"])]
                    print("checking",current,flush=True)
            outcome["exit_code"]=proc.wait()
        save()
        if outcome["exit_code"]!=0:
            tail=(report/"console.log").read_text(encoding="utf-8").splitlines()[-40:]
            raise RuntimeError(f"CLI exited at {current}: {tail}")
        assert current==STAGES[-1] and outcome["stages"]==STAGES[:-1]
        complete(current)
        print("verified delivered archive",json.dumps(outcome),flush=True)


if __name__=="__main__":
    extract(Path(sys.argv[1]),Path(sys.argv[2]))
