"""Independently rebuild the last two degree-ten formulas and check their LRAT proofs."""

from collections import Counter
from itertools import combinations
import json
import mmap
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from baseline import baseline
from exact.general import complete_fixed_edges
from exact.local_driver import check_pressure, restrict
from exact.page_cnf import Formula
from verification.audit_three_ten import bounded, build
from verification.audit_unique_ten import digest, verify_records


ROOT_RUN = "51fe3b84-7eea-4703-98f9-5ae91ee5df15"
FIRST = "dee75dc1-d830-4436-bdb9-229fa8ea4423"
FINAL = "59f5abab-1292-4203-bcf5-0346389799bf"
FINAL_RANGES = [(10,12),(13,15)]
PROFILE = "P1 P1 C8"


def read(path):
    return json.loads(path.read_bytes())


def at_least_two(f, prefix, witnesses):
    for i in range(len(witnesses)):
        f.clause(*prefix, *witnesses[:i], *witnesses[i+1:])


def guarded(f, inputs, maximum, gate):
    start = len(f.clauses)
    bounded(f, inputs, maximum)
    for i in range(start,len(f.clauses)):
        f.clauses[i] += (-gate,)


def spine(f, edge, zero, pages, endpoints):
    f.clause(-zero, edge)
    f.clause(-edge, zero, *pages)
    for page in pages:
        f.clause(-zero, -page)
    for high in endpoints:
        at_least_two(f, (-high,-edge,zero), pages)


def controls():
    # Directly assign every bit of a small spine with four page indicators.
    f = Formula(8)
    spine(f,1,2,[5,6,7,8],[3,4])
    for word in range(256):
        edge,zero,h,k = [bool(word & (1<<i)) for i in range(4)]
        pages = (word>>4).bit_count()
        allowed = zero == (edge and pages==0) and not (edge and (h or k) and pages==1)
        assert complete_fixed_edges(f,range(8),word) == allowed
    # The two degree implications and the exactly-two zero flags.
    g, z = Formula(5), Formula(5)
    incident = [1,2,3,4]
    guarded(g,incident,2,-5)
    guarded(g,[-i for i in incident],1,5)
    guarded(z,incident,2,5)
    at_least_two(z,(-5,),incident)
    for word in range(32):
        high = bool(word & 16)
        count = (word & 15).bit_count()
        assert complete_fixed_edges(g,range(5),word) == (high == (count>=3))
        assert complete_fixed_edges(z,range(5),word) == (not high or count==2)
    return {"spine_truth_assignments":256,"degree_truth_assignments":32,"zero_count_truth_assignments":32}


def add_lex(f, moves):
    previous = []
    for i,(a,b) in enumerate(moves):
        f.clause(*previous, a, -b)
        if i+1<len(moves):
            nxt = f.variable()
            f.clause(*previous, -a, -b, nxt)
            f.clause(*previous, a, b, nxt)
            previous = [-nxt]


def rebuild(bounds, destination, expected_root_hash):
    edges = list(combinations(range(25),2))
    ids = {e:i for i,e in enumerate(edges,1)}
    ring = {tuple(sorted((3+i,3+(i+1)%8))) for i in range(8)}
    f = build(ring,flexible_degrees=True)
    f.write(destination)
    assert digest(destination) == expected_root_hash

    def edge(u,v):
        return ids[tuple(sorted((u,v)))]

    seen = set()
    for isolates in ((1,2),(2,1)):
        for image_of_zero in range(8):
            for step in (7,1):
                cycle = tuple(3+(image_of_zero+i*step)%8 for i in range(8))
                p = (0, *isolates, *cycle, *range(11,25))
                assert p not in seen and {tuple(sorted((p[u],p[v]))) for u,v in ring} == ring
                seen.add(p)
                moves = [(var,edge(p[u],p[v])) for (u,v),var in ids.items()
                         if u>0 and v>10 and var!=edge(p[u],p[v])]
                add_lex(f,moves)
    assert len(seen) == 32

    # Read each red-triangle variable from the clause that forces it.
    # Check the three reverse clauses so it denotes exactly this triangle.
    pages = {e:[] for e in edges}
    for i, triple in enumerate(combinations(range(25),3)):
        sides = list(combinations(triple,2))
        clause = f.clauses[8*i]
        assert tuple(-ids[e] for e in sides)==clause[:-1]
        t = clause[-1]
        for j,e in enumerate(sides,1):
            assert f.clauses[8*i+j] == (-t,ids[e])
            pages[e].append(t)
    high = [f.variable() for _ in range(25)]
    zero_at = [[] for _ in high]
    for (u,v),var in ids.items():
        witnesses = pages[u,v]
        assert len(witnesses) == len(set(witnesses)) == 23
        zero = f.variable()
        spine(f,var,zero,witnesses,(high[u],high[v]))
        zero_at[u].append(zero)
        zero_at[v].append(zero)
    for u,flag in enumerate(high):
        incident = [edge(u,v) for v in range(25) if v!=u]
        guarded(f,incident,9,-flag)
        guarded(f,[-i for i in incident],14,flag)
        guarded(f,zero_at[u],2,flag)
        at_least_two(f,(-flag,),zero_at[u])
    f.clause(high[0])
    lo,hi = bounds
    bounded(f,high[1:],hi-1)
    bounded(f,[-v for v in high[1:]],25-lo)
    return f


def directory(root, row):
    a,b = row["range"]
    return root/row["run"]/f"count-{a:02d}-{b:02d}"


def verify_coverage(data):
    group = data/"all-ten-pages"
    old, new = [read(group/run/"manifest.json") for run in (FIRST,FINAL)]
    merged = read(group/FINAL/"combined-coverage.json")
    prior = read(group/FIRST/"prism-audit.json")
    assert digest(group/FIRST/"manifest.json") == new["parent_manifest_sha256"]
    assert old["degree_range"]==new["degree_range"]==[7,10]
    assert old["degree_ten_pages"]==new["degree_ten_pages"]==[0,0]+[2]*8
    assert old["parent_cnf_sha256"]==new["parent_cnf_sha256"]
    common = read(data/"flexible-root-audit"/ROOT_RUN/"audit.json")
    assert merged["root_catalogue_audit"]==ROOT_RUN
    assert [r["cnf_sha256"] for r in common["formulas"] if r["name"]==PROFILE] == [
        new["parent_cnf_sha256"]]*2
    proven = {r["name"] for r in common["formulas"] if r["status"]=="UNSAT"}
    anchors = set(common["anchors"])
    assert len(proven)==4 and len(anchors)==3 and not (proven & anchors)
    assert common["remaining"]==[PROFILE] and PROFILE not in proven | anchors
    assert common["catalogue"]=={"weighted":98,"open":8}
    assert [(c["range"],c["status"]) for c in old["cases"] if c["status"]!="UNSAT"] == [
        ([10,15],"UNKNOWN")]
    assert [tuple(c["range"]) for c in new["cases"]]==FINAL_RANGES

    leaves = {}
    for source,report in ((FIRST,old),(FINAL,new)):
        for row in report["cases"]:
            if row["status"]!="UNSAT":
                continue
            b = tuple(row["range"])
            assert b not in leaves
            leaves[b] = dict(run=source, **{k:row[k] for k in ("range","cnf_sha256","proof_sha256","lrat")})
    assert len(merged["leaves"])==len(leaves)==6
    assert sorted(merged["leaves"],key=lambda x:x["range"])==[leaves[b] for b in sorted(leaves)]
    covered=Counter(k for lo,hi in leaves for k in range(lo,hi+1))
    assert sum(covered.values())==25 and set(covered)==set(range(1,26))
    assert merged["excluded_counts"]==sorted(covered) and merged["open_counts"]==[]
    old_replays = {tuple(c["interval"]):c for c in prior["ranges"] if c["status"]=="UNSAT"}
    assert set(old_replays)=={b for b,r in leaves.items() if r["run"]==FIRST}
    for b,info in old_replays.items():
        c=leaves[b]
        source=directory(group,c)
        assert info["steps"]==c["lrat"]["lrat_additions"] and info["empty"]==1
        assert info["clauses"]==c["lrat"]["cnf_clauses"]
        assert info["cnf_sha256"]==c["cnf_sha256"]==digest(source/"formula.cnf")
        assert info["proof_sha256"]==c["proof_sha256"]==digest(source/"proof.lrat")
    assert prior["total_steps"]==sum(r["steps"] for r in old_replays.values())==605859
    return leaves,new,merged


def audit(data, output):
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")
    output.mkdir(parents=True,exist_ok=False)
    print("::orx:: "+json.dumps({"phase":"verify","step":0,"of":1}),flush=True)
    print("baseline", baseline(), "encoding controls", controls(), flush=True)
    leaves,report,merged = verify_coverage(data)
    print("::orx:: "+json.dumps({"phase":"verify","step":1,"of":1}),flush=True)
    checked = []
    with TemporaryDirectory() as temp:
        cnf = Path(temp)/"regenerated.cnf"
        for i,b in enumerate(FINAL_RANGES,1):
            check_pressure()
            row = leaves[b]
            folder = directory(data/"all-ten-pages",row)
            f = rebuild(b,cnf,report["parent_cnf_sha256"])
            f.write(cnf)
            assert digest(cnf)==row["cnf_sha256"]==digest(folder/"formula.cnf")
            proof=folder/"proof.lrat"
            assert digest(proof)==row["proof_sha256"]
            with proof.open("rb") as source, mmap.mmap(source.fileno(),0,access=mmap.ACCESS_READ) as raw:
                result=verify_records(f,raw)
            assert result=={"steps":row["lrat"]["lrat_additions"],"empty":1,"clauses":row["lrat"]["cnf_clauses"]}
            record={**row,**result,"variables":f.variables,"proof_bytes":proof.stat().st_size}
            del f
            (output/f"{b[0]}-{b[1]}.json").write_text(json.dumps(record,indent=2),encoding="utf8")
            checked.append(record)
            print("Verified",json.dumps(record),flush=True)
            print("::orx:: "+json.dumps({"phase":"replay","step":i,"of":2,"m":{
                "verified_ranges":i,"empty_clauses":sum(r["empty"] for r in checked),
                "new_steps":sum(r["steps"] for r in checked)}}),flush=True)
    total = sum(r["lrat"]["lrat_additions"] for r in leaves.values())
    assert total==merged["lrat_additions"]==898146
    outcome={"red_degree_range":[7,10],"maximum_red_degree":10,"order":25,"root_profiles":106,
             "intervals":[list(b) for b in sorted(leaves)],"degree_ten_counts":list(range(1,26)),
             "prior_independently_replayed_steps":605859,"new_replayed_steps":sum(r["steps"] for r in checked),
             "total_steps":total,"new_empty_clauses":sum(r["empty"] for r in checked),
             "root_cnf_sha256":report["parent_cnf_sha256"],"final":checked,
             "input_coverage_sha256":digest(data/"all-ten-pages"/FINAL/"combined-coverage.json")}
    (output/"audit.json").write_text(json.dumps(outcome,indent=2),encoding="utf8")
    print("Complete coverage",json.dumps({k:v for k,v in outcome.items() if k not in ("final","degree_ten_counts")}),flush=True)


def run():
    print("local caps",restrict(memory_mib=448,minimum_mib=220),flush=True)
    data=Path.home()/".local/share/openresearch/files/book-ramsey/theory-certificates"
    audit(data,data/"final-ten-range-audit"/os.environ["ORX_RUN_ID"])


if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive",type=Path)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    print(restrict(memory_mib=448,minimum_mib=220),flush=True)
    audit(args.archive,args.output)
