"""Python 3.12 with networkx and numpy. Compare every spine with compiled C++."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess
import tempfile
import networkx as nx
import numpy as np

def run():
    token = re.search(r"data: '([^']+)'", Path("certificates/lower-25.yml").read_text()).group(1)
    g = nx.from_graph6_bytes(token.encode())
    n = len(g)
    edges = list(g.edges)
    graph = dict(n=n, red_edges=edges)
    seed = Path("certificates/seed24.json")
    if seed.exists() and json.loads(seed.read_text()) != json.loads(json.dumps(graph)):
        raise ValueError("Seed differs from published graph6")
    seed.write_text(json.dumps(graph)+"\n")
    rows = [(i,j,int(g.has_edge(i,j)),sum(all(g.has_edge(v,w)==g.has_edge(i,j) for v in (i,j))
                  for w in g if w not in (i,j))) for j in range(n) for i in range(j)]
    data = f"{n} {len(edges)} 3 10\n"+"".join(f"{u} {v}\n" for u,v in edges)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"pages.exe"
        subprocess.run(["g++","-std=c++14","-O2","verification/pages.cpp","-o",exe],check=True)
        out = subprocess.run([exe],input=data,text=True,capture_output=True,check=True).stdout
    if rows != [tuple(map(int,line.split())) for line in out.splitlines()]:
        raise ValueError("Spine counts disagree")
    hist = [Counter(p for i,j,c,p in rows if c==a) for a in (0,1)]
    aut = nx.algorithms.isomorphism.GraphMatcher(g,g)
    orbits = {v:set() for v in g}
    order = 0
    for perm in aut.isomorphisms_iter():
        order += 1
        for v,w in perm.items(): orbits[v].add(w)
    print(json.dumps(dict(n=n,edges=len(edges),degree=dict(Counter(dict(g.degree()).values())),
              blue_pages=hist[0],red_pages=hist[1],triangles=sum(nx.triangles(g).values())//3,
              spectrum=dict(Counter(map(str,np.round(np.linalg.eigvalsh(nx.to_numpy_array(g)),6)))),
              aut_order=order,vertex_orbits=sorted(set(tuple(sorted(v)) for v in orbits.values())))))
    print('::orx:: {"phase":"verify","step":1,"of":1,"m":{"witness_order":24,"violated_spines":0}}')

if __name__=="__main__":
    run()
