"""Build the eight P3 case-two representatives in the published case labels."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys


def representatives(case):
    masks = dict(enumerate(case["exterior_masks"],3))
    def group(mask):
        return sorted(u for u,c in masks.items() if c==mask)
    assert tuple(len(group(i)) for i in range(8))==(7,4,2,2,4,1,2,0)
    assert case["low_red_edges"]==[[0,1],[1,2]]
    t, = group(5)
    result = []
    for r in range(1,4):
        for s in range(r,4):
            for z_middle in range(2):
                if (r==1)+(s==1)+z_middle>1:
                    continue
                fixed = {}
                for side,length in ((1,r),(4,s)):
                    left,right = group(side|2)
                    path = [left]+group(side)+[right]
                    path.insert(length,t)
                    path_edges = set(tuple(sorted(e)) for e in zip(path,path[1:]))
                    for e in combinations(sorted(path),2):
                        fixed[e] = int(e in path_edges)
                    assert len(path_edges)==6 and all(masks[u]&side for u in path)
                zred = set(group(0)[:3-z_middle]+group(2)[:z_middle])
                for z in group(0)+group(2):
                    fixed[tuple(sorted((t,z)))] = int(z in zred)
                tn = [u for u in masks if u!=t and fixed[tuple(sorted((u,t)))]]
                assert len(tn)==7 and sum(bool(masks[u]&2) for u in tn)<=1
                edges = list(combinations(sorted(masks),2))
                units = [i if fixed[e] else -i for i,e in enumerate(edges,1) if e in fixed]
                assert len(units)==len(fixed)==51 and sum(fixed.values())==15
                result.append(dict(short_arms=[r,s],z_middle=z_middle,t=t,
                                   fixed_edges=[[u,v,red] for (u,v),red in sorted(fixed.items())],
                                   dimacs_units=units))
    assert len(result)==8
    return result


if __name__=="__main__":
    spec = json.loads(Path(sys.argv[1]).read_text())
    cases = representatives(spec["cases"][1])
    output = dict(n=25,low_vertices=[0,1,2],case_index=2,
                  edge_variables="1-based lexicographic pairs of vertices 3..24; positive red",
                  symmetry="Generate base CNF without its original lex constraints before adding these units.",
                  cases=cases)
    Path(sys.argv[2]).write_text(json.dumps(output,indent=1)+"\n")
    print(len(cases),"representatives",Counter(len(c["dimacs_units"]) for c in cases))
