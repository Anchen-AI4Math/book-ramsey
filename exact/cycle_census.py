"""Build the portable C99 eight-cycle catalogue and audit the resulting binary records."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import tempfile
import time

from .cyclic import write_json
from .eight_cycle import GROUPS, IMAGES, KIND, PAIR_CAP, classify, degree_counts
from .local_driver import MIB, RESERVE, free_bytes, restrict


def checksum(path):
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for data in iter(lambda: stream.read(1 << 18), b""):
            result.update(data)
    return result.hexdigest()


def normalized(groups):
    return min(tuple(sorted(image[g] for g in groups)) for image in IMAGES)


def verify_record(data, e):
    weight, *groups = data
    if len(groups) != 16 or groups != sorted(groups) or any(g not in KIND for g in groups):
        raise ValueError("Incorrect sorted 16-triple record")
    if degree_counts(groups) != [6]*8 or sum(g in GROUPS[37] for g in groups) != e:
        raise ValueError("Incorrect replication or 025 multiplicity")
    for (u, v), bound in PAIR_CAP.items():
        if sum((g >> u & 1) and (g >> v & 1) for g in groups) > bound:
            raise ValueError("A cycle-pair capacity is exceeded")
    images = {tuple(sorted(p[g] for g in groups)) for p in IMAGES}
    if len(images) != weight:
        raise ValueError("Incorrect recorded orbit size")
    return min(images)


def inspect(out, rows, full=False):
    raw_anchors = 0
    bins = {}
    expected_two = {normalized(d["masks"]) for d in classify()["representatives"]}
    for e, vectors, anchor_orbits, raw, orbits, stored in rows:
        if e in bins:
            raise ValueError("Repeated census bin")
        path = out / f"designs-{e:02d}.bin"
        if path.stat().st_size != 17*stored or stored > orbits:
            raise ValueError("Incorrect record count")
        weights = 0
        checked = set()
        nchecked = 0
        with tempfile.TemporaryDirectory() as tmp, path.open("rb") as stream:
            database = None
            if full and stored > 50000:
                database = sqlite3.connect(str(Path(tmp)/"representatives.sqlite"))
                database.execute("CREATE TABLE orbit(key BLOB PRIMARY KEY) WITHOUT ROWID")
            for i in range(stored):
                data = stream.read(17)
                weights += data[0]
                if full or e==2 or i in (0, stored//2, stored-1):
                    representative = verify_record(data, e)
                    if database is not None:
                        database.execute("INSERT INTO orbit VALUES (?)",(bytes(representative),))
                    else:
                        if representative in checked:
                            raise ValueError("Duplicate normalized attachment")
                        checked.add(representative)
                    nchecked += 1
            if database is not None:
                database.close()
        if stored == orbits and weights != raw:
            raise ValueError("Orbit weights do not reproduce the labelled count")
        if e==2 and (checked != expected_two or (raw,orbits)!=(160,10)):
            raise ValueError("Disagreement with the independent E=2 construction")
        raw_anchors += vectors
        bins[e] = {"anchor_vectors":vectors, "anchor_orbits":anchor_orbits, "labelled":raw,
                   "orbits":orbits, "stored":stored, "sum_stored_weights":weights,
                   "checked_records":nchecked, "record_sha256":checksum(path)}
    if len(rows)==17 and (raw_anchors != 3**8 or sorted(bins) != list(range(17))):
        raise ValueError("Missing anchor coverage")
    return bins


def limited_call(command, log, seconds):
    started = time.monotonic()
    minimum = free_bytes()
    if minimum < RESERVE:
        return None, "memory reserve", minimum//MIB
    reason = None
    with log.open("wb") as stream:
        child = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=stream, stderr=subprocess.STDOUT)
        try:
            while True:
                try:
                    return child.wait(timeout=0.25), reason, minimum//MIB
                except subprocess.TimeoutExpired:
                    minimum = min(free_bytes(),minimum)
                    if minimum < RESERVE:
                        reason = "memory reserve"
                    elif time.monotonic()-started >= seconds:
                        reason = "wall-clock limit"
                    if reason:
                        child.kill()
                        return child.wait(), reason, minimum//MIB
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()


def parse_rows(path):
    rows = []
    for line in path.read_text(encoding="ascii",errors="replace").splitlines():
        fields = line.split()
        if len(fields)==6 and all(f.isdigit() for f in fields):
            rows.append(tuple(map(int,fields)))
    return rows


def explore(out):
    out.mkdir(parents=True,exist_ok=False)
    src = Path(__file__).with_suffix(".c").resolve()
    compiler = shutil.which("gcc") or shutil.which("clang")
    if compiler is None:
        raise FileNotFoundError("Use a local C99 compiler such as GCC or Clang")
    started = time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / ("cycle-census.exe" if os.name=="nt" else "cycle-census")
        command = [compiler,"-std=c99","-O2","-Wall","-Wextra",str(src),"-o",str(binary)]
        code, reason, minimum = limited_call(command,out/"compiler.log",30)
        if code != 0:
            raise RuntimeError(f"Compilation failed ({reason}): {(out/'compiler.log').read_text(errors='replace')}")
        version = subprocess.check_output([compiler,"--version"],text=True).splitlines()[0]
        write_json(out/"build.json",{"compiler":version,"flags":command[1:5],
                                     "source_sha256":checksum(src),"executable_sha256":checksum(binary)})
        code, reason, minimum = limited_call([str(binary),str(out)],out/"native.log",180)
    if code != 0 and reason is None:
        raise RuntimeError(f"Native census failed: {(out/'native.log').read_text(errors='replace')[-1000:]}")
    rows = parse_rows(out/"native.log")
    bins = inspect(out,rows)
    complete = code == 0 and len(bins)==17
    summary = {"complete":complete,"finished_bins":len(bins),"anchor_vectors":sum(r[1] for r in rows),
               "labelled":sum(r[3] for r in rows),"orbits":sum(r[4] for r in rows),
               "saved":sum(r[5] for r in rows),"seconds":round(time.monotonic()-started,3),
               "minimum_free_mib":minimum,"stop":reason,"bins":bins}
    write_json(out/"summary.json",summary)
    print("E, vectors, anchor orbits, labelled designs, design orbits, saved")
    for row in sorted(rows):
        print(*row)
    print("Eight-cycle census",json.dumps({k:v for k,v in summary.items() if k!="bins"}),flush=True)
    return summary


def run():
    out = Path.home()/".local/share/openresearch/files/book-ramsey/eight-cycle-census"/os.environ["ORX_RUN_ID"]
    print('::orx:: {"phase":"census","step":0,"of":17}',flush=True)
    answer = explore(out)
    keys = ("finished_bins","anchor_vectors","labelled","orbits","saved")
    print("::orx:: "+json.dumps({"phase":"census","step":answer["finished_bins"],"of":17,
                                "m":{k:answer[k] for k in keys}}),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--out",type=Path)
    action.add_argument("--audit",type=Path)
    args = parser.parse_args()
    print(restrict(memory_mib=160,minimum_mib=80),flush=True)
    if args.out:
        explore(args.out.resolve())
    else:
        bins = inspect(args.audit,parse_rows(args.audit/"native.log"),full=True)
        print("Fully checked representative records:",sum(b["checked_records"] for b in bins.values()))
