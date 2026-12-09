"""Look for a short, explicitly checkable clique cover of the saturated edges."""
import json
from itertools import combinations
from pathlib import Path

def run():
    seed=json.loads(Path("certificates/seed24.json").read_text())
    vertices=set(range(seed["n"]))
    edges={frozenset(e) for e in seed["red_edges"]}
    def blue(u,v):
        return u!=v and {u,v} not in edges
    saturated={frozenset((u,v)) for u,v in combinations(vertices,2)
               if blue(u,v) and sum(blue(u,w) and blue(v,w) for w in vertices)==9}
    triples=[set(t) for t in combinations(sorted(vertices),3)
             if all(frozenset(e) in saturated for e in combinations(t,2))]
    def cover(left):
        if not left: return []
        for triple in triples:
            if min(left) in triple and triple<=left:
                tail=cover(left-triple)
                if tail is not None: return [sorted(triple),*tail]
        return None
    partition=cover(vertices)
    print(json.dumps(dict(saturated_edges=len(saturated),saturated_triangles=len(triples),partition=partition)))

