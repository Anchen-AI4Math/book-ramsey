import json
from pathlib import Path
import subprocess
import tempfile
from itertools import combinations
from verifier import evaluate

def decode(a,b,x):
    e=[[v,24] for v in range(12)]
    for i,j in combinations(range(12),2):
        if a>>(j-i)&1: e.append([i,j])
        if b>>(j-i)&1: e.append([i+12,j+12])
    e.extend([i,j+12] for i in range(12) for j in range(12) if x>>((j-i)%12)&1)
    return dict(n=25,red_edges=e)

def cayley(product):
    def diff(i,j):
        if product: return 5*((i//5-j//5)%5)+(i%5-j%5)%5
        return (i-j)%25
    reps=[i for i in range(1,25) if i<diff(0,i)]
    assert len(reps)==12
    best=None
    valid=0
    for code in range(4096):
        red={z for k,i in enumerate(reps) if code>>k&1 for z in (i,diff(0,i))}
        score=0
        for d in reps:
            color=d in red
            pages=sum((v in red)==color and (diff(v,d) in red)==color for v in range(1,25) if v!=d)
            score+=25*max(0,pages-(2 if color else 9))
        if best is None or score<best[0]: best=(score,code)
        valid+=score==0
    score,code=best
    red={z for k,i in enumerate(reps) if code>>k&1 for z in (i,diff(0,i))}
    g=dict(n=25,red_edges=[[i,j] for i,j in combinations(range(25),2) if diff(i,j) in red])
    assert evaluate(g)["excess_pages"]==score
    print(json.dumps(dict(group="C5xC5" if product else "C25",assignments=4096,valid=valid,best=best)))

def run():
    cp=Path("apex-checkpoints")
    cp.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"apex.exe"
        subprocess.run(["g++","-O3","-std=c++14","src/apex.cpp","-o",exe],check=True)
        rows=[]
        for lo in range(0,4096,256):
            file=cp/f"{lo}.json"
            if not file.exists():
                row=list(map(int,subprocess.check_output([exe,str(lo),str(lo+256)],text=True).split()))
                part=file.with_suffix(".tmp")
                part.write_text(json.dumps(row))
                part.replace(file)
            rows.append(json.loads(file.read_text()))
    best=min((r for r in rows if r[0]),key=lambda r:r[2])
    metrics=evaluate(decode(*best[3:]))
    assert metrics["excess_pages"]==best[2]
    # 7 inside masks in A (empty, antipodal, or one of five opposite pairs).
    # 62 inside masks in B (all except empty and antipodal alone).
    kept=sum(r[0] for r in rows)
    assert kept==2*7*62*4096
    print(json.dumps(dict(total=2**26,retained=kept,solutions=sum(r[1] for r in rows),best=metrics,masks=best[3:])))
    for product in (False,True): cayley(product)

