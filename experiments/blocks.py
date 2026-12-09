"""Shard by canonical cross mask. Restart with the same checkpoint directory."""
import json
from pathlib import Path
import subprocess
import tempfile
import sys
from verifier import evaluate

def graph(p,a,b,x):
    edges=[]
    for i in range(p):
        for j in range(p):
            d=(j-i)%p
            if i<j:
                if a>>d&1: edges.append([i,j])
                if b>>d&1: edges.append([p+i,p+j])
            if x>>d&1: edges.append([i,p+j])
    return dict(n=2*p,red_edges=edges)

def run():
    root=Path(sys.argv[1]) if len(sys.argv)>1 else Path("block-checkpoints")
    root.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"blocks.exe"
        subprocess.run(["g++","-std=c++14","-O3","src/bicirculant.cpp","-o",exe],check=True)
        def shard(*args):
            return list(map(int,subprocess.check_output([exe,*map(str,args)],text=True).split()))
        # Full independent positive and negative checks in a smaller odd cyclic group.
        p=5
        total=good=0
        for a in (0,18,12,30):
            for b in (0,18,12,30):
                for x in range(32):
                    total+=1
                    good+=evaluate(graph(p,a,b,x))["violated_spines"]==0
        assert shard(5)[:2]==[total,good]
        rows=[]
        for lo in range(0,8192,256):
            f=root/f"{lo}.json"
            if not f.exists():
                row=shard(13,lo,lo+256)
                part=f.with_suffix(".tmp")
                part.write_text(json.dumps(row))
                part.replace(f)
            rows.append(json.loads(f.read_text()))
        covered=sum(v[0] for v in rows)
        assert covered==2**25
        best=min((v for v in rows if v[0]),key=lambda v:v[2])
        witness=graph(13,*best[3:])
        metrics=evaluate(witness)
        assert metrics["excess_pages"]==best[2]
        print(json.dumps(dict(scope=covered,valid=sum(v[1] for v in rows),masks=best[3:],best=metrics)))
        (root/"best.json").write_text(json.dumps(witness))
        print('::orx:: '+json.dumps(dict(phase="verify",step=1,of=1,m=dict(covered=covered,excess_pages=best[2]))))

