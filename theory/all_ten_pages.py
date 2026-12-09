"""Histogram-free SAT with the page counts of every maximum-degree vertex."""
from collections import Counter
from itertools import combinations
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from baseline import baseline
from exact.general import complete_fixed_edges, edge_id, instance, lex_ge
from exact.local_driver import RESERVE, free_bytes, restrict
from exact.lrat import replay
from exact.page_cnf import Formula
from theory.three_low_sat import SEED, bound, digest, interval, proof_control, run_binary_lrat, solver_path
from theory.unique_ten_sat import SPEC, root_instance, verify_model


# These disjoint intervals include the distinguished root itself.
RANGES = ((10,12),(13,15))
PARENT = "dee75dc1-d830-4436-bdb9-229fa8ea4423"
PARENT_MANIFEST = "79d04747c3c3842afcf3fa96f896e8403841e3b70b1bcd7ba32baed4a541070c"
SECONDS = 150
CONFLICTS = 650_000
PROOF_BYTES = 144 << 20


def at_least_two(f, literals, guard):
    # For each possible single true input, demand another one.
    for i in range(len(literals)):
        f.clause(*guard, *literals[:i], *literals[i+1:])


def structural_constraints(f, edges, pages, n, degree, zeros):
    ids = {e:i for i,e in enumerate(edges,1)}
    high = [f.variable() for _ in range(n)]
    zero_edges = [[] for _ in range(n)]
    for (u,v), edge in ids.items():
        witnesses = pages[u,v]
        zero = f.variable()
        # zero is equivalent to a red spine with no red page.
        f.clause(-zero,edge)
        f.clause(-edge,zero,*witnesses)
        for w in witnesses:
            f.clause(-zero,-w)
        for endpoint in (u,v):
            zero_edges[endpoint].append(zero)
            at_least_two(f,witnesses,[-high[endpoint],-edge,zero])
    for u, flag in enumerate(high):
        incident = [edge_id(ids,u,v) for v in range(n) if v!=u]
        # The base imposes degree <= degree. These implications determine flag in both directions.
        bound(f,incident,degree-1,condition=-flag)
        bound(f,[-x for x in incident],len(incident)-degree,condition=flag)
        loc = zero_edges[u]
        bound(f,loc,zeros,condition=flag)
        if zeros==2:
            at_least_two(f,loc,[-flag])
        else:
            bound(f,[-x for x in loc],len(loc)-zeros,condition=flag)
    return high


def root_group(f, edges, profile):
    ids = {e:i for i,e in enumerate(edges,1)}
    colored = set(map(tuple,profile["red_inside"]))
    seen = set()
    for swap in (False,True):
        for shift in range(8):
            for sign in (-1,1):
                perm = list(range(25))
                if swap:
                    perm[1],perm[2] = 2,1
                for i in range(8):
                    perm[3+i] = 3+(shift+sign*i)%8
                assert tuple(perm) not in seen
                seen.add(tuple(perm))
                assert {tuple(sorted((perm[i],perm[j]))) for i,j in colored}==colored
                moved = []
                for (u,v),edge in ids.items():
                    if u==0 or v<=10:
                        continue
                    image = edge_id(ids,perm[u],perm[v])
                    if image!=edge:
                        moved.append((edge,image))
                lex_ge(f,moved)
    assert len(seen)==32


def build(count_range):
    profile = json.loads(SPEC.read_bytes())[1]
    assert profile["profile"]=="P1 P1 C8"
    pages = {}
    f,edges = root_instance(profile,red_page_literals=pages)
    root_group(f,edges,profile)
    high = structural_constraints(f,edges,pages,25,10,2)
    f.clause(high[0])
    lo,hi = count_range
    interval(f,high[1:],lo-1,hi-1)
    return f,edges


def controls():
    # K5 has attainable nonvacuous positives: a universal root over K3 + one isolate.
    # Pin the true flags as well as all edges so the small checker can propagate counters.
    pages = {}
    f,edges = instance(5,3,5,lex=False,degree_cut=False,red_page_literals=pages)
    high = structural_constraints(f,edges,pages,5,4,1)
    cutoff = len(f.clauses)
    counts = Counter()
    for mask in range(1024):
        adj = [set() for _ in high]
        for i,(u,v) in enumerate(edges):
            if mask >> i & 1:
                adj[u].add(v)
                adj[v].add(u)
        active = [len(a)==4 for a in adj]
        valid = all(len(adj[u]&adj[v])<=2 for u,v in edges if v in adj[u])
        for u in range(5):
            actual = sorted(len(adj[u]&adj[v]) for v in adj[u])
            if active[u] and actual!=[0,2,2,2]:
                valid = False
        for var,bit in zip(high,active):
            f.clause(var if bit else -var)
        assert complete_fixed_edges(f,edges,mask)==valid,mask
        counts["valid_active" if valid and any(active) else "valid_inactive" if valid else "rejected"]+=1
        del f.clauses[cutoff:]
        if valid and mask%11==0:
            for j,(var,bit) in enumerate(zip(high,active)):
                f.clause(var if bit!=(j==0) else -var)
            assert not complete_fixed_edges(f,edges,mask)
            counts["false_flag_rejected"]+=1
            del f.clauses[cutoff:]
    assert all(counts[key] for key in ("valid_active","valid_inactive","rejected","false_flag_rejected"))
    z = Formula(6)
    test_lits = list(range(1,6))
    bound(z,test_lits,2,condition=6)
    at_least_two(z,test_lits,[-6])
    for assignment in range(64):
        assert complete_fixed_edges(z,range(6),assignment)==(
            not (assignment & 32) or (assignment & 31).bit_count()==2)
    counts["two_zero_gate_controls"] = 64
    return dict(counts)


def inherited(path):
    manifest = path/"manifest.json"
    assert digest(manifest)==PARENT_MANIFEST
    old = json.loads(manifest.read_bytes())
    assert old["profile"]=="2P1+C8" and old["degree_range"]==[7,10]
    assert old["degree_ten_pages"]==[0,0]+[2]*8
    leaves = []
    for row in old["cases"]:
        if row["status"]!="UNSAT":
            continue
        a,b = row["range"]
        source = path/f"count-{a:02d}-{b:02d}"
        assert row["lrat"]["lrat_additions"]>0
        assert row["cnf_sha256"]==digest(source/"formula.cnf")
        assert row["proof_sha256"]==digest(source/"proof.lrat")
        leaves.append(dict(run=PARENT,**{k:row[k] for k in ("range","cnf_sha256","proof_sha256","lrat")}))
    counts = [k for leaf in leaves for k in range(leaf["range"][0],leaf["range"][1]+1)]
    assert sorted(counts+[k for a,b in RANGES for k in range(a,b+1)])==list(range(1,26))
    return leaves


def replay_cases(path, rows):
    with TemporaryDirectory() as temp:
        for row in rows:
            a,b = row["range"]
            folder = path/f"count-{a:02d}-{b:02d}"
            f,_ = build((a,b))
            rebuilt = Path(temp)/"formula.cnf"
            f.write(rebuilt)
            del f
            assert digest(rebuilt)==row["cnf_sha256"]==digest(folder/"formula.cnf")
            if row["status"]=="UNSAT":
                assert digest(folder/"proof.lrat")==row["proof_sha256"]
                assert replay(rebuilt,folder/"proof.lrat",binary=True)==row["lrat"]


def coverage(path):
    report = json.loads((path/"manifest.json").read_bytes())
    assert report["ranges"]==[list(r) for r in RANGES]
    prior = path.parent/PARENT
    leaves = inherited(prior)
    assert leaves==report["inherited"]
    replay_cases(prior,[dict(status="UNSAT",**leaf) for leaf in leaves])
    replay_cases(path,report["cases"])
    saved = json.loads((path/"combined-coverage.json").read_bytes())
    assert saved==combined(report,path.name)


def combined(report,run):
    leaves = list(report["inherited"])
    for row in report["cases"]:
        if row["status"]=="UNSAT":
            leaves.append(dict(run=run,**{k:row[k] for k in ("range","cnf_sha256","proof_sha256","lrat")}))
    counts = sorted(k for leaf in leaves for k in range(leaf["range"][0],leaf["range"][1]+1))
    assert len(counts)==len(set(counts)) and set(counts)<=set(range(1,26))
    return dict(profile=report["profile"],leaves=leaves,excluded_counts=counts,
                open_counts=sorted(set(range(1,26))-set(counts)),
                root_catalogue_audit="51fe3b84-7eea-4703-98f9-5ae91ee5df15",
                lrat_additions=sum(leaf["lrat"]["lrat_additions"] for leaf in leaves))


def main():
    caps = restrict(540,260)
    out = (Path.home()/".local/share/openresearch/files/book-ramsey/theory-certificates"
           /"all-ten-pages"/os.environ["ORX_RUN_ID"])
    out.mkdir(parents=True)
    if shutil.disk_usage(out).free < 800 << 20:
        raise RuntimeError("Insufficient disk space for the two proof streams")
    print('::orx:: {"phase":"verify","step":0,"of":1}',flush=True)
    print("baseline 1024",baseline(),"local",caps,flush=True)
    # Compare the unchanged parent subformula with the independently audited archive.
    with TemporaryDirectory() as temp:
        base,_ = root_instance(json.loads(SPEC.read_bytes())[1])
        base_path = Path(temp)/"parent.cnf"
        base.write(base_path)
        parent_sha = digest(base_path)
        assert parent_sha=="373478c771e8f4328fc1c53672795bbc6f7d856269a3f3e9b4e301c318859f11"
        del base
    solver = solver_path()
    report = dict(ranges=RANGES,profile="2P1+C8", degree_range=[7,10],degree_ten_pages=[0,0]+[2]*8,
                  parent_cnf_sha256=parent_sha,
                  seed=SEED,seconds=SECONDS,conflicts=CONFLICTS,proof_bytes_limit=PROOF_BYTES,
                  solver_version=subprocess.check_output([str(solver),"--version"],text=True).strip(),
                  solver_sha256=digest(solver),controls=controls(),proof_control=proof_control(solver),cases=[])
    report["inherited"] = inherited(out.parent/PARENT)
    report["parent_manifest_sha256"] = PARENT_MANIFEST
    print("controls",report["controls"],"solver",report["solver_version"],flush=True)
    manifest = out/"manifest.json"
    def save():
        seen = {tuple(r["range"]) for r in report["cases"]}
        report["unvisited"] = [r for r in RANGES if r not in seen]
        report["excluded_counts"] = sorted(k for r in report["cases"] if r["status"]=="UNSAT"
                                           for k in range(r["range"][0],r["range"][1]+1))
        manifest.write_text(json.dumps(report,indent=2),encoding="utf-8")
        (out/"combined-coverage.json").write_text(json.dumps(combined(report,out.name),indent=2),encoding="utf-8")
    save()
    print('::orx:: {"phase":"verify","step":1,"of":1}',flush=True)
    for step,(a,b) in enumerate(RANGES,1):
        if free_bytes()<RESERVE:
            break
        folder = out/f"count-{a:02d}-{b:02d}"
        folder.mkdir()
        f,edges = build((a,b))
        cnf = folder/"formula.cnf"
        f.write(cnf)
        row = dict(range=[a,b],cnf_sha256=digest(cnf),variables=f.variables,clauses=len(f.clauses))
        del f
        row.update(run_binary_lrat(folder,solver,CONFLICTS,PROOF_BYTES,SECONDS))
        if row["status"]=="SAT":
            row["verification"] = verify_model(folder,edges)
            graph = json.loads((folder/"witness.json").read_bytes())
            degree = Counter(v for e in graph["red_edges"] for v in e)
            assert a<=sum(d==10 for d in degree.values())<=b
        (folder/"result.json").write_text(json.dumps(row,indent=2),encoding="utf-8")
        report["cases"].append(row)
        save()
        print("range",a,b,row["status"],row["stop_reason"],row.get("lrat"),flush=True)
        print("::orx:: "+json.dumps(dict(phase="completion",step=step,of=len(RANGES),
              m=dict(certified_unsat=sum(r["status"]=="UNSAT" for r in report["cases"]),
                     found_witness=int(row["status"]=="SAT")))),flush=True)
        if row["status"]=="SAT" or row["stop_reason"]=="memory":
            break
    print("excluded high counts",report["excluded_counts"],"unvisited",report["unvisited"],flush=True)


if __name__=="__main__":
    import sys
    coverage(Path(sys.argv[1]))
