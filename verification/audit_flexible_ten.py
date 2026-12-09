"""Replay the root catalogue, maximal-attachment inequalities and histogram-free SAT."""
from collections import Counter, defaultdict
from itertools import combinations
import json
from math import comb
import os
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory

from baseline import baseline
from exact.local_driver import check_pressure, restrict
from verification.audit_three_ten import build
from verification.audit_unique_ten import component_name, digest, verify_binary


DATA = Path.home() / ".local/share/openresearch/files/book-ramsey/theory-certificates"
RUNS = ("52fa46a6-d8fc-43d4-aa2b-d354ac3d06e0", "332110e7-abb4-47ac-8e70-11dbf7952766")


def load(path):
    return json.loads(path.read_bytes())


def anchor_key(parts, mask):
    """Smallest binary mask after all component reflections, rotations and swaps."""
    start = 0
    groups = defaultdict(list)
    for part in parts:
        size = int(part[1:])
        bits = [(mask >> (start + i)) & 1 for i in range(size)]
        images = [seq[j:] + seq[:j] for seq in (bits, bits[::-1])
                  for j in (range(size) if part[0] == "C" else [0])]
        groups[part].append(min(sum(bit << i for i, bit in enumerate(seq)) for seq in images))
        start += size
    for values in groups.values():
        values.sort()
    result = start = 0
    for part in parts:
        result |= groups[part].pop() << start
        start += int(part[1:])
    return result


def anchor_gap(parts, anchor, weights):
    # Fixed set R consists of S (ten red neighbors), root 10, and anchor 11.
    fixed = [set() for _ in range(12)]
    def link(i, j):
        fixed[i].add(j)
        fixed[j].add(i)
    offset = 0
    for part in parts:
        size = int(part[1:])
        for v in range(offset, offset + size - 1):
            link(v, v + 1)
        if part[0] == "C":
            link(offset, offset + size - 1)
        offset += size
    for v in range(10):
        link(v, 10)
        if anchor >> v & 1:
            link(v, 11)
    assert all(isinstance(w, int) and w >= 0 for w in weights.values())
    vertices = set(range(12))
    pairs = []
    for j, i in combinations(range(12), 2):
        red = j in fixed[i]
        used = (len(fixed[i] & fixed[j]) if red else
                len(vertices - {i,j} - fixed[i] - fixed[j]))
        pairs.append((j,i,red,(2 if red else 9)-used))
    best = None
    # Each remaining point has 11 potential red neighbors in R (all except 10).
    for attachment in range(2048):
        small = attachment & 1023
        if small.bit_count() > anchor.bit_count():
            continue
        adj = {v for v in range(10) if small >> v & 1}
        if attachment >> 10:
            adj.add(11)
        p = len(adj)
        contrib = {}
        page_count = 0
        for j,i,red,cap in pairs:
            inc = int((j in adj and i in adj) if red else (j not in adj and i not in adj))
            if inc > cap:
                break
            contrib[f"e{i}-{j}"] = 13*inc - cap
            page_count += inc
        else:
            lower, upper = max(0,7-p), min(12,10-p)
            for i in range(12):
                d = len(fixed[i])
                a = int(i in adj)
                contrib[f"+d{i}"] = 13*a - (10-d)
                contrib[f"-d{i}"] = -13*a - (d-7)
                if a:
                    room = 2-len(fixed[i] & adj)
                    if room < 0:
                        break
                    upper = min(upper, 13-max(0,7-d)+room)
                else:
                    room = 9-len(vertices - {i} - fixed[i] - adj)
                    if room < 0:
                        break
                    lower = max(lower, 12-(10-d)-room)
            else:
                for j in range(lower,upper+1):
                    for key in weights:
                        if key[0] not in ("U","X"):
                            continue
                        ell = int(key[1:])
                        tangent = 2*ell*(12-p) + (2*p-12)*j
                        const = 12*ell*(ell+1)
                        if key[0] == "U":
                            cost = tangent - 3*j*(12-j) + 7*j
                            cap = 18*comb(13,2)-6*comb(13,3)+const
                        else:
                            cost = tangent + 2*page_count + 7*p
                            cap = 9*12*13+const
                        contrib[key] = 13*cost-cap
                    gap = sum(w*contrib[key] for key,w in weights.items())
                    best = gap if best is None else min(best,gap)
    return best


def audit():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled for this checker")
    print("resources", restrict(460,210), flush=True)
    print('::orx:: {"phase":"verify","step":0,"of":1}', flush=True)
    print("1024 five-vertex controls; K11,11", baseline(), flush=True)
    catalogue = DATA / "maximum-degree-9-11"
    replay = runpy.run_path(str(catalogue / "replay_profiles.py"))
    profiles = load(catalogue / "degree10-profiles.json")
    assert set(profiles) == replay["all_profiles"](10)
    for name, record in profiles.items():
        replay["verify_one"](10,name,record)
    survivors = {name for name, r in profiles.items() if r["reason"]=="open"}
    counts = Counter(r["reason"] for r in profiles.values())
    print("catalogue", dict(counts), flush=True)
    folders = [DATA / "batch-degree-ten-sat" / run for run in RUNS]
    spec = load(folders[0] / "unique-ten-profiles.json")
    assert spec == load(folders[1] / "unique-ten-profiles.json")
    assert len(survivors) == len(spec) == 8
    assert survivors == {entry["profile"] for entry in spec}
    by_index = defaultdict(list)
    for folder in folders:
        manifest = load(folder/"manifest.json")
        assert manifest["degree_range"] == [7,10]
        for row in manifest["profiles"]:
            by_index[row["index"]].append((folder,row))
    weights = load(Path(__file__).with_name("degree-ten-anchor-weights.json"))
    assert set(weights).isdisjoint(spec[i-1]["profile"] for i in by_index)
    assert len(weights) + len(by_index) == len(survivors)
    anchor_report = {}
    for name, records in weights.items():
        parts = name.split()
        reps = {anchor_key(parts,m) for m in range(1024) if m.bit_count() <= 6}
        assert set(map(int,records)) == reps
        margins = []
        for m in sorted(reps):
            check_pressure()
            row = records[str(m)]
            assert row["why"] == "weighted"
            gap = anchor_gap(parts,m,row["weights"])
            assert gap == row["margin"] and gap > 0, (name,m,gap,row["margin"])
            margins.append(gap)
        anchor_report[name] = dict(orbits=len(reps), minimum_gap=min(margins))
        print("anchors", name, anchor_report[name], flush=True)
    print('::orx:: {"phase":"verify","step":1,"of":1}', flush=True)
    proof_rows = []
    with TemporaryDirectory() as tmp:
        cnf = Path(tmp)/"rebuilt.cnf"
        for step,(i,records) in enumerate(sorted(by_index.items()),1):
            check_pressure()
            entry = spec[i-1]
            red = set(map(tuple,entry["red_inside"]))
            assert component_name(red) == entry["profile"]
            f = build(red, flexible_degrees=True)
            f.write(cnf)
            sha = digest(cnf)
            for folder, row in records:
                src = folder/f"profile-{i:02d}"
                assert row["profile"]==entry["profile"] and row["status"] in {"UNKNOWN","UNSAT"}
                assert sha == row["cnf_sha256"] == digest(src/"formula.cnf")
                result = dict(run=folder.name, index=i, name=entry["profile"], status=row["status"], cnf_sha256=sha)
                if row["status"]=="UNSAT":
                    proof = src/"proof.lrat"
                    assert digest(proof)==row["proof_sha256"]
                    result.update(verify_binary(f,proof), proof_sha256=row["proof_sha256"])
                    assert result["empty"]==1 and result["steps"]==row["lrat"]["lrat_additions"]
                proof_rows.append(result)
                print("formula",result,flush=True)
            del f
            print("::orx:: "+json.dumps(dict(phase="completion", step=step, of=len(by_index),
                  m=dict(certified_unsat=sum(r["status"]=="UNSAT" for r in proof_rows)))),flush=True)
    remaining = sorted(survivors-set(weights)-{r["name"] for r in proof_rows if r["status"]=="UNSAT"})
    output = DATA/"flexible-root-audit"/os.environ["ORX_RUN_ID"]
    output.mkdir(parents=True)
    report = dict(catalogue=counts,anchors=anchor_report,formulas=proof_rows,remaining=remaining,
                  lrat_steps=sum(r.get("steps",0) for r in proof_rows))
    (output/"audit.json").write_text(json.dumps(report,indent=2),encoding="utf-8")
    print("remaining",remaining,"checked LRAT steps",report["lrat_steps"],flush=True)
