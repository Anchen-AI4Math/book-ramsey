"""Build the eight P3 case-two representatives in the published case labels."""
from collections import Counter
from itertools import combinations, product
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


def centered_path_permutations(case, split):
    """Fix Z, and independently reverse or exchange two centered paths."""
    if split["short_arms"] != [3, 3]:
        raise ValueError("This symmetry requires two centered paths")
    fixed = {(u, v): color for u, v, color in split["fixed_edges"]}
    paths = []
    for side in (1, 4):
        points = [u for u, m in enumerate(case["exterior_masks"], 3) if m & side]
        adjacent = {u: {v for v in points if u != v and fixed[min(u, v), max(u, v)]}
                    for u in points}
        path = [min(u for u in points if len(adjacent[u]) == 1)]
        for _ in range(6):
            neighbor, = adjacent[path[-1]].difference(path)
            path.append(neighbor)
        if path[3] != split["t"]:
            raise ValueError("The path is not centered at the shared vertex")
        paths.append(path)

    low_edges = set(map(tuple, case["low_red_edges"]))
    fixed.update({edge: int(edge in low_edges) for edge in combinations(range(3), 2)})
    for v, attachment in enumerate(case["exterior_masks"], 3):
        fixed.update({(u, v): attachment >> u & 1 for u in range(3)})

    for exchange, reverse_first, reverse_last in product((False, True), repeat=3):
        permutation = list(range(25))
        if exchange:
            permutation[0], permutation[2] = 2, 0
        for index, reverse in enumerate((reverse_first, reverse_last)):
            target = paths[index ^ exchange]
            for u, v in zip(paths[index], reversed(target) if reverse else target):
                permutation[u] = v
        if len(set(permutation)) != 25 or any(
            fixed.get(tuple(sorted((permutation[u], permutation[v])))) != color
            for (u, v), color in fixed.items()
        ):
            raise ValueError("The permutation moves a fixed color")
        yield permutation


if __name__=="__main__":
    spec = json.loads(Path(sys.argv[1]).read_text())
    cases = representatives(spec["cases"][1])
    output = dict(n=25,low_vertices=[0,1,2],case_index=2,
                  edge_variables="1-based lexicographic pairs of vertices 3..24; positive red",
                  symmetry="Generate base CNF without its original lex constraints before adding these units.",
                  cases=cases)
    Path(sys.argv[2]).write_text(json.dumps(output,indent=1)+"\n")
    print(len(cases),"representatives",Counter(len(c["dimacs_units"]) for c in cases))
