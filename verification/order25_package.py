"""Assemble local evidence from fixed snapshots, then test the relocated package."""
from hashlib import file_digest
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZIP_DEFLATED, ZIP_STORED

from exact.local_driver import check_pressure, restrict


CODE = {"degree":"09358fc74ac406fa5170679dc9298ba1522bcd1b",
        "nine":"93bf9382e3997ec57fc4bf614ddbebf234697200",
        "roots":"a49dd5134ba9ff8b1f99c2f8f9cde7dc36bdb75a",
        "ten":"1bf598f074cf528fe2543c73a58e939eb0a5c2f6",
        "ten-independent":"5435234e6dbb903aa18d9f755cddffaae1a34640"}
THEORY = Path("theory-certificates")
NINE = "29f979ab-84fc-4aaf-b0b4-099c5cbdbc73"
ROOTS = "51fe3b84-7eea-4703-98f9-5ae91ee5df15"
COUNT_RUNS = ("dee75dc1-d830-4436-bdb9-229fa8ea4423","59f5abab-1292-4203-bcf5-0346389799bf")
ROOT_RUNS = ("52fa46a6-d8fc-43d4-aa2b-d354ac3d06e0","332110e7-abb4-47ac-8e70-11dbf7952766")


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream,"sha256").hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def inputs(archive):
    chosen = set()
    def add(relative):
        path = archive/relative
        if not path.is_file():
            raise FileNotFoundError(path)
        chosen.add(path)
    def tree(relative):
        folder = archive/relative
        if not folder.is_dir():
            raise FileNotFoundError(folder)
        for path in folder.rglob("*"):
            if path.is_file() and path.suffix in {".json",".zip",".cnf",".lrat",".bin",".tree",".tsv",".md",".py"}:
                add(path.relative_to(archive))
    for folder in ("seven-low-sat/5384e04f-cb09-4a6b-ac49-0cdbe29099b0",
                   "theory-certificates/five-low-sat/befa5ab8-45f0-414f-99e2-d03081c6ca49",
                   "theory-certificates/five-low-sat/7fb7362d-fa20-4626-8785-0b7b8a144cec",
                   "theory-certificates/three-low-cycles/ce90a628-a1b9-42a5-8326-84f108415bc0",
                   "three-low-triangle-five/9b0db6fc-42a7-4d0e-b01e-10a3dac27478",
                   "three-low-triangle-six/98afbb91-8eaa-48fc-a177-fb153efd0e38",
                   "three-low-triangle-seven/8d675e40-568c-47b7-8c19-7444fa62869c",
                   "three-low-triangle-seven-final/4feb12a6-3ad6-44d2-a25b-5f7c9583665c",
                   "eight-cycle-outer/fecf4860-536f-4291-bed0-d6caed68fbef",
                   THEORY/"maximum-degree-9-11", Path("maximum-nine-audit")/NINE,
                   THEORY/"final-ten-range-audit/c43077b2-d652-4ca2-bab6-50e84e1c6363"):
        tree(folder)
    add("eight-cycle/cobalt-full-audit.json")
    add(THEORY/"three-low/cases.json")
    path_data = THEORY/"three-low-sat"
    path_index = path_data/"32d7a342-a23a-41e5-b264-bde2f1f84596/path-coverage.json"
    add(path_index)
    for row in read(archive/path_index)["certificates"]:
        name = f"case-{row['case']:02d}"
        if row["subcase"] is not None:
            name += f"-subcase-{row['subcase']:02d}"
        for filename in ("formula.cnf","proof.lrat"):
            add(path_data/row["run"]/name/filename)
    add(THEORY/"flexible-root-audit"/ROOTS/"audit.json")
    for run in ROOT_RUNS+COUNT_RUNS:
        root_batch = run in ROOT_RUNS
        folder = THEORY/("batch-degree-ten-sat" if root_batch else "all-ten-pages")/run
        add(folder/"manifest.json")
        if root_batch:
            add(folder/"unique-ten-profiles.json")
        report = read(archive/folder/"manifest.json")
        rows = report["profiles" if root_batch else "cases"]
        for row in rows:
            name = (f"profile-{row['index']:02d}" if root_batch else "count-%02d-%02d"%tuple(row["range"]))
            for filename in ("result.json","formula.cnf"):
                add(folder/name/filename)
            if row["status"]=="UNSAT":
                add(folder/name/"proof.lrat")
        for filename in ("combined-coverage.json","prism-audit.json","audit-page-ranges.py","xenon-audit.json"):
            if (archive/folder/filename).is_file():
                add(folder/filename)
    return sorted(chosen)


def build(repository, archive, out):
    out.mkdir(parents=True,exist_ok=False)
    selected = inputs(archive)
    if shutil.disk_usage(out).free < (3<<30):
        raise RuntimeError("The package and relocated replay need 3 GiB of local disk")
    inputs_sha = [(archive/"maximum-nine-audit"/NINE/"coverage.json",
                   "f5ce6a09bf9cb3412a646a48716c3e2cd2ed053c63c29f9d6ccb2d2c8185c497"),
                  (archive/THEORY/"flexible-root-audit"/ROOTS/"audit.json",
                   "ddfb0cc51e8b85bdb825278e3aed60ebc4b97b5b8c8cfe588bf1a54f446ea82f")]
    assert all(digest(p)==s for p,s in inputs_sha)
    final = read(archive/THEORY/"all-ten-pages"/COUNT_RUNS[1]/"combined-coverage.json")
    assert final["open_counts"]==[] and final["excluded_counts"]==list(range(1,26))
    assert final["lrat_additions"]==898146
    here = Path(__file__).resolve().parent
    with TemporaryDirectory() as temp:
        work = Path(temp)
        staged = work/"package"
        staged.mkdir()
        inventory = {"sources":CODE, "run_commits":read(here/"order25-revisions.json"), "files":{}}
        for name,commit in CODE.items():
            members = subprocess.check_output(["git","-C",str(repository),"ls-tree","--name-only",commit],text=True).splitlines()
            included = [k for k in ("baseline.py","verifier.py","certificates","results","exact","theory","verification")
                        if k in members]
            target = work/(name+".zip")
            subprocess.run(["git","-C",str(repository),"archive","--format=zip","-o",str(target),commit,"--",*included],check=True)
            with ZipFile(target) as source:
                source.extractall(staged/"source"/name)
        for path in selected:
            check_pressure()
            dest = staged/"evidence"/path.relative_to(archive)
            dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(path,dest)
        shutil.copyfile(here/"order25_replay.py",staged/"replay.py")
        shutil.copyfile(here/"order25-package.md",staged/"README.md")
        archive_path = out/"order25-evidence.zip"
        with ZipFile(archive_path,"x",compression=ZIP_DEFLATED,compresslevel=1) as z:
            for path in sorted(staged.rglob("*")):
                if path.is_file():
                    check_pressure()
                    relative = path.relative_to(staged).as_posix()
                    inventory["files"][relative] = dict(bytes=path.stat().st_size,sha256=digest(path))
                    z.write(path,relative,compress_type=ZIP_STORED if path.suffix==".zip" else ZIP_DEFLATED)
            raw = json.dumps(inventory,indent=2,sort_keys=True).encode()+b"\n"
            z.writestr("inventory.json",raw)
        (out/"inventory.json").write_bytes(raw)
        shutil.copyfile(staged/"README.md",out/"README.md")
        checks = [f"{digest(out/n)}  {n}" for n in ("order25-evidence.zip","inventory.json","README.md")]
        (out/"SHA256SUMS.txt").write_text("\n".join(checks)+"\n",encoding="ascii")
        print("portable archive",archive_path,"files",len(inventory["files"]),"bytes",archive_path.stat().st_size,flush=True)
        print("::orx:: "+json.dumps(dict(phase="package",step=1,of=1,m=dict(files=len(inventory["files"])))),flush=True)
        # All subsequent reads of proofs use the new extraction, never the project store.
        relocated = work/"relocated"
        with ZipFile(archive_path) as z:
            z.extractall(relocated)
        completed = []
        for i,stage in enumerate(("hashes","witness","degree","nine","roots","ten"),1):
            check_pressure()
            with (out/f"replay-{stage}.log").open("w",encoding="utf-8") as log:
                # This worker and its descendants inherit the package job's OS limits.
                command = [sys.executable,"-c","import sys; from replay import run; run(sys.argv[1])",stage]
                result = subprocess.run(command,cwd=relocated,stdout=log,stderr=subprocess.STDOUT)
            if result.returncode:
                lines=(out/f"replay-{stage}.log").read_text(encoding="utf-8",errors="replace").splitlines()
                causes=[s for s in lines if "Error:" in s and not s.startswith("subprocess.CalledProcessError:")]
                raise RuntimeError(f"Relocated replay failed in {stage}: {causes or lines[-4:]}")
            completed.append(stage)
            (out/"replay-result.json").write_text(json.dumps(dict(stages=completed,
                archive_sha256=checks[0].split()[0],file_count=len(inventory["files"])),indent=2),encoding="utf-8")
            print("::orx:: "+json.dumps(dict(phase="replay",step=i,of=6,m=dict(stages_verified=i))),flush=True)


def run():
    limits = restrict(600,300)
    archive = Path.home()/".local/share/openresearch/files/book-ramsey"
    repository = Path(os.environ.get("BOOK_RAMSEY_REPOSITORY","D:/users/self_projects/math/book-ramsey"))
    print("offline package resources",limits,flush=True)
    build(repository,archive,archive/"order25-reproduction"/os.environ["ORX_RUN_ID"])
