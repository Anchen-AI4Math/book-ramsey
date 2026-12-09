"""Mutually exclusive deficit tables for case 344, the last case-seven outer design."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from .cyclic import triangle_score, write_json
from .local_driver import free_bytes, RESERVE, restrict
from .triangle_seven import catalogue, degree, graph, GROUPS, limit, preparation, SOURCE


PARENT = "8d675e40-568c-47b7-8c19-7444fa62869c"
DESIGN = 344


def table_instances():
    c = catalogue()[DESIGN]
    assert c == {"single_groups": [[0, 1, 2, 4]] * 3, "empty_group": [0, 3, 3, 5, 5, 6, 6], "orbit_size": 1}
    a = graph(c)
    tables, _, choices = preparation(a)
    assert len(tables) == len(set(tables)) == 24
    upper = [sum(limit(19+i,x,a[19+i]>>x&1) - (a[19+i]&a[x]).bit_count() for x in grp)
             for i,grp in enumerate(GROUPS[:3])]
    records = []
    for t in sorted(tables):
        inside = []
        for i in range(3):
            allowed = [g for g in range(64) if choices[i] >> g & 1 and upper[i]-2*g.bit_count() == t[i][i]]
            if not allowed:
                raise ValueError("A diagonal deficit has no supported internal graph")
            inside.append(sum(1<<g for g in allowed))
        payload = " ".join(map(str, [*a, *(k for row in t for k in row), *inside])) + " exact"
        records.append((t, inside, payload))
    return a, records


def compile_checker(folder):
    exe = folder / ("last.exe" if os.name == "nt" else "last")
    compiler = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([compiler, "-O2", "-std=c++17", str(Path(__file__).with_name("triangle_seven_rows.cpp")), "-o", str(exe)], check=True)
    return exe


def verify_table(exe, path, payload, expected, timeout=None):
    got = subprocess.check_output([str(exe), str(path), "replay"], input=payload, text=True, timeout=timeout).split()
    if got != ["replayed", str(expected)] or path.stat().st_size != expected:
        raise ValueError("Incomplete tree replay")
    return sha256(path.read_bytes()).hexdigest()


def check_parent(parent):
    evidence = json.loads((parent / "cases.json").read_bytes())
    cases = catalogue()
    metadata = json.loads((parent / "summary.json").read_bytes())
    assert json.loads((parent / "catalogue.json").read_bytes())["classes"] == cases
    assert len(cases) == len(evidence) == 350
    closed = []
    for i, (record, c) in enumerate(zip(evidence, cases)):
        assert (record["case"], record["weight"]) == (i,c["orbit_size"])
        if record["status"] in ("tree","margin"):
            closed.append(i)
        else:
            assert (i,record["status"]) == (DESIGN,"unknown")
    assert len(closed) == metadata["excluded"] == 349 and metadata["unresolved_ids"] == [DESIGN]
    assert sum(cases[i]["orbit_size"] for i in closed) == metadata["covered_weight"] == 1860
    return {"parent_run":PARENT,"parent_directory":"three-low-triangle-seven/"+PARENT,
            "parent_cases_sha256":sha256((parent/"cases.json").read_bytes()).hexdigest(),
            "parent_summary_sha256":sha256((parent/"summary.json").read_bytes()).hexdigest(),
            "parent_excluded_ids":closed, "parent_replayed_nodes":metadata["replayed_nodes"]}


def whole_graph(a, rows):
    from verifier import evaluate
    assert len(rows) == 19
    full = [v | rows[x] if x<19 else v for x,v in enumerate(a)]
    assert all((full[u]>>v&1)==(full[v]>>u&1) for u,v in combinations(range(25),2))
    assert [m.bit_count() for m in full] == [degree(i) for i in range(25)]
    g = {"n":25,"red_edges":[[u,v] for u,v in combinations(range(25),2) if full[u]>>v&1]}
    assert len(g["red_edges"]) == 111 and evaluate(g,3,10)["violated_spines"] == 0 and triangle_score(g,3,10) == (0,0)
    return g


def run():
    root = Path.home()/".local/share/openresearch/files/book-ramsey"
    parent = root/"three-low-triangle-seven"/PARENT
    out = root/"three-low-triangle-seven-final"/os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True,exist_ok=False)
    source = check_parent(parent)
    a, instances = table_instances()
    shutil.copyfile(SOURCE,out/"catalogue.json")
    shutil.copyfile(Path(__file__).with_name("triangle-seven-final.md"),out/"coverage.md")
    records = [{"table_id":i,"table":t,"allowed_four_graph_masks":gs,"status":"unvisited"}
               for i,(t,gs,_) in enumerate(instances)]
    write_json(out/"tables.json",records)
    print("Case 344 has 24 distinct exact deficit tables, parent exclusions",len(source["parent_excluded_ids"]),flush=True)
    print('::orx:: {"phase":"outer","step":0,"of":24}',flush=True)
    close = 0
    deadline = time.monotonic()+120
    with tempfile.TemporaryDirectory() as tmp:
        exe = compile_checker(Path(tmp))
        for i,(_,_,payload) in enumerate(instances):
            left = deadline-time.monotonic()
            if left<1 or free_bytes()<RESERVE:
                break
            path = out/f"table-{i:02d}.tree"
            try:
                got = subprocess.check_output([str(exe),str(path),str(min(6,left)),"250000"],
                                              input=payload,text=True,timeout=min(10,left+1)).split()
                status,n = got[0],int(got[1])
                if status == "tree":
                    digest = verify_table(exe,path,payload,n,timeout=20)
                    records[i].update(status=status,nodes=n,sha256=digest)
                    close += 1
                elif status == "unknown":
                    records[i].update(status=status,attempted_nodes=n)
                elif status == "witness":
                    write_json(out/"witness.json",whole_graph(a,list(map(int,got[2:]))))
                    records[i]["status"]="witness"
                    break
                else:
                    raise ValueError("Unknown native result")
            except subprocess.TimeoutExpired:
                records[i].update(status="unknown")
            write_json(out/"tables.json",records)
            print("::orx:: "+json.dumps({"phase":"outer","step":i+1,"of":24,"m":{"certified_tables":close}}),flush=True)
    write_json(out/"tables.json",records)
    counts = Counter(r["status"] for r in records)
    nodes = sum(r.get("nodes",0) for r in records)
    aggregate = dict(source,design=DESIGN,table_counts=dict(counts),certified_tables=close,final_replayed_nodes=nodes,
                     class_designs_excluded=349+int(close==24),class_designs_total=350,
                     class_placement_weight_excluded=1860+int(close==24),class_placement_weight_total=1861,
                     class_replayed_nodes=source["parent_replayed_nodes"]+nodes,all_tables_excluded=close==24,
                     unresolved_tables=[r["table_id"] for r in records if r["status"] not in ("tree","witness")],
                     tables_sha256=sha256((out/"tables.json").read_bytes()).hexdigest())
    write_json(out/"combined-coverage.json",aggregate)
    print("Final table results",json.dumps({k:v for k,v in aggregate.items() if k not in source}),flush=True)
    print("::orx:: "+json.dumps({"phase":"outer","step":24-counts["unvisited"],"of":24,"m":{
        "certified_tables":close,"replayed_nodes":nodes,"class_excluded":aggregate["class_designs_excluded"]}}),flush=True)


def audit(directory):
    _, instances = table_instances()
    saved = json.loads((directory/"tables.json").read_bytes())
    coverage = json.loads((directory/"combined-coverage.json").read_bytes())
    assert len(saved)==24 and coverage["tables_sha256"]==sha256((directory/"tables.json").read_bytes()).hexdigest()
    total=closed=0
    with tempfile.TemporaryDirectory() as tmp:
        exe=compile_checker(Path(tmp))
        for i,(record,(t,graphs,payload)) in enumerate(zip(saved,instances,strict=True)):
            assert (record["table_id"],record["table"],record["allowed_four_graph_masks"])==(i,list(map(list,t)),graphs)
            if record["status"]=="tree":
                path=directory/f"table-{i:02d}.tree"
                assert verify_table(exe,path,payload,record["nodes"])==record["sha256"]
                closed+=1
                total+=record["nodes"]
    assert (closed,total)==(coverage["certified_tables"],coverage["final_replayed_nodes"])
    return {"tables":closed,"pivots":total}


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--audit",required=True,type=Path)
    args=cli.parse_args()
    print(restrict(memory_mib=224,minimum_mib=100))
    print(audit(args.audit))
