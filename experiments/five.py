"""One bounded job per seed/method; validate, then checkpoint atomically."""
import json
from pathlib import Path
import subprocess
import tempfile
import time
from verifier import evaluate

def decode(mask):
    edges=[]
    k=0
    for i in range(5):
        for j in range(i,5):
            for d in (range(1,3) if i==j else range(5)):
                if mask>>k&1:
                    edges.extend([[5*i+x,5*j+(x+d)%5] for x in range(5)])
                k+=1
    return dict(n=25,red_edges=edges)

def run():
    checkpoint=Path("five-checkpoints")
    checkpoint.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"five.exe"
        subprocess.run(["g++","-O3","-std=c++14","src/five_orbits.cpp","-o",exe],check=True)
        for seed in (310,311,312):
            for method in (0,1):
                output=checkpoint/f"{seed}-{method}.json"
                if not output.exists():
                    start=time.monotonic()
                    score,mask=map(int,subprocess.check_output([exe,str(seed),str(method)],text=True).split())
                    candidate=decode(mask)
                    metrics=evaluate(candidate)
                    if score!=metrics["excess_pages"]: raise ValueError("Score mismatch")
                    item=dict(seed=seed,anneal=method,mask=mask,seconds=time.monotonic()-start,metrics=metrics)
                    temp=output.with_suffix(".tmp")
                    temp.write_text(json.dumps(item))
                    temp.replace(output)
                print(output.read_text(),flush=True)

