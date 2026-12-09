"""All 2^n assignments to a new vertex, pruned by saturated old blue spines."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from verifier import evaluate

def run():
    base=json.loads(Path("certificates/seed24.json").read_text())
    n=base["n"]
    red=[set() for _ in range(n)]
    for u,v in base["red_edges"]:
        red[u].add(v)
        red[v].add(u)
    forbidden=[0]*n
    for u,v in combinations(range(n),2):
        if v not in red[u] and n-2-len(red[u]|red[v])==9:
            forbidden[u]|=1<<v
            forbidden[v]|=1<<u
    sizes=Counter()
    best=None
    valid=0
    def visit(available,blue):
        nonlocal best,valid
        sizes[blue.bit_count()]+=1
        graph=dict(n=n+1,red_edges=base["red_edges"]+[[v,n] for v in range(n) if not blue>>v&1])
        result=evaluate(graph)
        value=(result["excess_pages"],result["violated_spines"],blue)
        if best is None or value<best: best=value
        valid+=result["violated_spines"]==0
        while available:
            bit=available&-available
            available^=bit
            visit(available&~forbidden[bit.bit_length()-1],blue|bit)
    visit((1<<n)-1,0)
    print(json.dumps(dict(scope=2**n,admissible_blue_sets=dict(sizes),valid=valid,best_among_admissible=best)))
    print('::orx:: '+json.dumps(dict(phase="verify",step=1,of=1,m=dict(valid_extensions=valid,admissible=sum(sizes.values())))))

