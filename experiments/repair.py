"""Single-process conflicts-on-demand exact Hamming balls, checkpointed per radius."""
import json
from pathlib import Path
from itertools import combinations
import subprocess
import tempfile
import time
from verifier import evaluate

def run():
    cp=Path("repair-checkpoints")
    cp.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"repair.exe"
        subprocess.run(["g++","-O3","-std=c++14","src/repair.cpp","-o",exe],check=True)
        def solve(g,r,b,k):
            e=g["red_edges"]
            data=f"{g['n']} {r} {b} {k} 35 {len(e)}\n"+"".join(f"{u} {v}\n" for u,v in e)
            lines=subprocess.check_output([exe],input=data,text=True).splitlines()
            result,nodes=map(int,lines[0].split())
            if result==1:
                solved=dict(n=g["n"],red_edges=[list(map(int,l.split())) for l in lines[1:]])
                assert evaluate(solved,r,b)["violated_spines"]==0
                norm=lambda graph:{tuple(sorted(edge)) for edge in graph["red_edges"]}
                assert len(norm(solved)^norm(g))<=k
            return result,nodes,(solved if result==1 else None)
        edges=list(combinations(range(5),2))
        def small(x): return dict(n=5,red_edges=[e for i,e in enumerate(edges) if x>>i&1])
        good=[x for x in range(1024) if not evaluate(small(x),1,1)["violated_spines"]]
        for x in (0,3,107,361,904):
            distance=min((x^y).bit_count() for y in good)
            for k in (max(0,distance-1),distance):
                assert solve(small(x),1,1,k)[0]==int(k>=distance)
        for name in ("near25","unrestricted25"):
            g=json.loads(Path("certificates",name+".json").read_text())
            for k in (4,6,8):
                f=cp/f"{name}-{k}.json"
                if not f.exists():
                    start=time.monotonic()
                    res,nodes,graph=solve(g,3,10,k)
                    row=dict(seed=name,radius=k,result={-1:"timeout",0:"excluded",1:"witness"}[res],
                             nodes=nodes,seconds=time.monotonic()-start)
                    if graph: row["graph"]=graph
                    part=f.with_suffix(".tmp")
                    part.write_text(json.dumps(row))
                    part.replace(f)
                row=json.loads(f.read_text())
                print(json.dumps(row),flush=True)
                if row["result"]!="excluded":break

