"""Five vertices outside a four-clique of degree-seven vertices at order 25."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import json
import os
import sys
import time

from exact.local_driver import RESERVE, free_bytes, restrict
from theory.degree_triples import exact_gap, screen


PAIRS = list(combinations(range(5), 2))


def catalogue():
    seen = set()
    out = []
    for graph in range(1024):
        if graph in seen:
            continue
        edges = [pair for i, pair in enumerate(PAIRS) if graph >> i & 1]
        orbit = {sum(1 << PAIRS.index(tuple(sorted((p[a], p[b]))))
                     for a,b in edges) for p in permutations(range(5))}
        out.append((graph, len(orbit)))
        seen.update(orbit)
    assert len(out) == 34 and sum(n for g,n in out) == len(seen) == 1024
    return out


def model(h, graph, red_cap=2, blue_cap=9, actual=None):
    # E is the group of five non-neighbors of the clique. Each of the
    # 16 private vertices belongs to the group of its unique clique neighbor.
    adj = [0]*5
    for k,(a,b) in enumerate(PAIRS):
        if graph >> k & 1:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
    rows = defaultdict(Counter)
    rhs = Counter()
    inequalities = set()
    limits, values = [], []
    def variable(key, bound):
        limits.append(bound)
        if actual is not None:
            values.append(actual[key])
        return len(limits)-1
    grades = [d for d in (8,9,10) if h[d-7]]
    offset = 23-blue_cap
    dmax = max(grades)
    for d in grades:
        rhs['count',d] = h[d-7]
    for a in range(5):
        rhs['vertex',a] = 1
        rhs['degree',a] = -adj[a].bit_count()
        for d in grades:
            # Each clique vertex forms a blue spine with a. Its common
            # red neighbors are a's neighbors in that one private group.
            if d-adj[a].bit_count() > 4*(d+7-offset):
                continue
            j = variable(('E',a,d),1)
            rows['vertex',a][j] = rows['count',d][j] = 1
            rows['degree',a][j] = -d
            for b in range(5):
                if b != a and not (adj[a] >> b & 1):
                    rows['pair',min(a,b),max(a,b)][j] -= d
    for a,b in PAIRS:
        edge = adj[a] >> b & 1
        rhs['pair',a,b] = (red_cap if edge else -offset) - (adj[a]&adj[b]).bit_count()
        inequalities.add(('pair',a,b))
    for mask in range(32):
        for d in grades:
            needed = d-1-mask.bit_count()
            # In each of the other three private groups, the root already
            # shares the private vertex's own clique neighbor.
            same_cap = min(3,red_cap)
            other_cap = min(4,d+7-offset-1)
            if needed < 0 or needed > same_cap+3*other_cap:
                continue
            j = variable(('private',mask,d),min(16,h[d-7]))
            rows['count',d][j] = 1
            rows['demand',mask,d][j] = -needed
            for same,cap in ((0,3*other_cap),(1,same_cap)):
                rows['group',mask,d,same][j] = -cap
                inequalities.add(('group',mask,d,same))
            for a in range(5):
                edge = mask >> a & 1
                rows['degree',a][j] += edge
                common_inside = (mask & adj[a]).bit_count()
                cap = red_cap if edge else d+dmax-offset
                rows['mixed',mask,d,a][j] = common_inside-cap
                inequalities.add(('mixed',mask,d,a))
            for a,b in PAIRS:
                if (mask >> a) & (mask >> b) & 1:
                    rows['pair',a,b][j] += 1
            for other in range(32):
                shared = (mask&other).bit_count()
                for same in (0,1):
                    if shared+same > red_cap:
                        continue
                    # Directed incidences of private red edges, retaining
                    # source degree, both E masks and common-group status.
                    k = variable(('flow',mask,d,other,same),16*(3 if same else 12))
                    rows['demand',mask,d][k] += 1
                    rows['group',mask,d,same][k] += 1
                    if mask != other:
                        key = ('balance',min(mask,other),max(mask,other),same)
                        rows[key][k] += 1 if mask<other else -1
                    for a in range(5):
                        if other >> a & 1:
                            rows['mixed',mask,d,a][k] += 1
    result,targets = [],[]
    for key in sorted(set(rows)|set(rhs),key=str):
        row,target = rows[key],rhs[key]
        if key in inequalities:
            maximum_slack = max(0,target-sum(v*limits[j] for j,v in row.items() if v<0))
            if actual is not None:
                values.append(target-sum(v*values[j] for j,v in row.items()))
            row[len(limits)] = 1
            limits.append(maximum_slack)
        if actual is not None:
            assert sum(v*values[j] for j,v in row.items())==target,key
        result.append(row)
        targets.append(target)
    if actual is not None:
        assert all(0<=v<=u for v,u in zip(values,limits))
    return result,targets,limits


def control():
    # Real 25-vertex graph, relaxed book caps. Put an 8-regular
    # circulant on the 21 exterior vertices; 0..4 are the empty group.
    adj = [{(i+delta)%21 for delta in (-4,-3,-2,-1,1,2,3,4)} for i in range(21)]
    graph = sum(1<<i for i,(a,b) in enumerate(PAIRS) if b in adj[a])
    masks = [sum(1<<a for a in adj[v] if a<5) for v in range(21)]
    actual = Counter()
    for a in range(5):
        actual['E',a,8] += 1
    for x in range(5,21):
        actual['private',masks[x],9] += 1
        for y in adj[x]:
            if y>=5:
                same = int((x-5)//4==(y-5)//4)
                actual['flow',masks[x],9,masks[y],same] += 1
    return len(model([4,5,16,0],graph,24,23,actual)[0])


@lru_cache(maxsize=3000)
def minimum_shared(width, counts, total):
    # Greedily allocate incidences to minimize a sum of binomial(t,2),
    # whose successive costs are 0,1,2,... . A degree-d private vertex
    # needs at least d-1-2-3(d-8) neighbors among all five E vertices.
    start = [max(0,5-2*i-(5-width)) for i in range(3)]
    remaining = total-sum(n*b for n,b in zip(counts,start))
    if remaining<0 or total>16*width:
        return None
    value = sum(n*b*(b-1)//2 for n,b in zip(counts,start))
    for k in range(width):
        used = min(remaining,sum(n for n,b in zip(counts,start) if b<=k))
        value += used*k
        remaining -= used
    assert remaining==0
    return value


def count_open(h,graph):
    adj = [set() for _ in range(5)]
    for j,(a,b) in enumerate(PAIRS):
        if graph>>j&1:
            adj[a].add(b)
            adj[b].add(a)
    subsets = [tuple(range(5))]+[q for k in (2,3,4) for q in combinations(range(5),k)]
    for ds in product(*(tuple(d for d in (8,9,10) if h[d-7] and
            d-len(adj[a])<=4*(d-7)) for a in range(5))):
        counts = tuple(h[d-7]-ds.count(d) for d in (8,9,10))
        if min(counts)<0:
            continue
        cap = {(a,b):(2 if b in adj[a] else ds[a]+ds[b]-14)-len(adj[a]&adj[b])
               for a,b in PAIRS}
        for q in subsets:
            total = sum(ds[a]-len(adj[a]) for a in q)
            needed = minimum_shared(len(q),counts,total)
            if needed is None or needed>sum(cap[pair] for pair in combinations(q,2)):
                break
        else:
            return True
    return False


def replay(path):
    data = json.loads(path.read_text())
    allowable = {g for g,_ in catalogue()}
    histograms = json.loads(Path('theory/four-sevens-input.json').read_text())
    seen = set()
    for rec in data:
        g,h = rec['graph'],rec['h']
        key = (g,tuple(h))
        assert g in allowable and h in histograms and key not in seen
        seen.add(key)
        if rec['status']=='excluded':
            assert exact_gap(*model(h,g),rec['weights'])==rec['gap']>0
        if rec['status']=='count_excluded':
            assert not count_open(h,g)
    print('integer replay',len(seen))


def main():
    resources = restrict(memory_mib=360,minimum_mib=42)
    with_lp = resources['memory_limit_mib']>=185
    print('resources',resources,'LP enabled',with_lp,flush=True)
    graphs = catalogue()
    print('induced graph coverage',len(graphs),sum(k for _,k in graphs),
          'control equalities',control(),flush=True)
    hs = json.loads(Path('theory/four-sevens-input.json').read_text())
    folder = Path.home()/'.local/share/openresearch/files/book-ramsey/theory-certificates/five-exterior'/os.environ['ORX_RUN_ID']
    folder.mkdir(parents=True)
    (folder/'graphs.json').write_text(json.dumps(graphs))
    path = folder/'cases.json'
    records = []
    start = time.monotonic()
    for graph,_ in graphs:
        for h in hs:
            if free_bytes()<RESERVE or time.monotonic()-start>220:
                break
            if not count_open(h,graph):
                row = dict(status='count_excluded')
            elif with_lp:
                row = screen(h,builder=lambda hist:model(hist,graph),seconds=0.40)
            else:
                row = dict(status='count_open')
            records.append(dict(graph=graph,h=h,**row))
        path.write_text(json.dumps(records))
        if len(records)%10 or free_bytes()<RESERVE or time.monotonic()-start>220:
            break
        n_cert = sum(row['status'] in ('excluded','count_excluded') for row in records)
        print('::orx:: '+json.dumps(dict(phase='completion',step=len(records),of=340,
              m=dict(certified_cells=n_cert))),flush=True)
    print('five-exterior coverage',dict(Counter(r['status'] for r in records)),
          'unvisited',340-len(records),flush=True)


if __name__=='__main__':
    replay(Path(sys.argv[1]))
