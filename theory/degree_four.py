"""Four-point degree-coloured consistency and integer exclusion certificates."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod
from pathlib import Path
import json
import os
import sys
import time

from exact.local_driver import RESERVE, free_bytes, restrict
from theory import degree_triples as three
from theory.neighborhood_profiles import adjacency, profiles


@cache
def edges(size):
    return tuple(combinations(range(size),2))


@cache
def relabelings(ds):
    pairs = edges(len(ds))
    return [tuple(pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs)
            for p in permutations(range(len(ds))) if tuple(ds[i] for i in p)==ds]


@cache
def canonical(ds,bits):
    return min(tuple(bits[k] for k in p) for p in relabelings(ds))


def graph_bits(vertices,adj):
    return tuple(int(v in adj[u]) for u,v in combinations(vertices,2))


def neighborhood_info(vertices,adj):
    inside = [sum(w in adj[v] for w in vertices) for v in vertices]
    sig = tuple(inside.count(i) for i in range(3))
    motifs = Counter(sum(graph_bits(t,adj)) for t in combinations(vertices,3))
    return sig,tuple(motifs[i] for i in range(4))


@cache
def shapes(d):
    choices = profiles(d) if d!=10 else (
        [(int(s[1:]),s[0]) for s in name.split()] for name in three.MAXIMUM_PROFILES)
    result = set()
    for p in choices:
        adj = [{i for i in range(d) if row >> i & 1} for row in adjacency(p)]
        result.add(neighborhood_info(tuple(range(d)),adj))
    return sorted(result)


def attachment_pair(a,b,i,j):
    key = tuple(sorted((i,j)))
    if a==b:
        swap = (0,2,1,3)
        key = min(key,tuple(sorted((swap[i],swap[j]))))
    return key


@cache
def quartet_columns(ds):
    columns = []
    for bits in product((0,1),repeat=6):
        if bits != canonical(ds,bits):
            continue
        charge = Counter()
        matrix = [[0]*4 for _ in range(4)]
        for (i,j),e in zip(edges(4),bits):
            matrix[i][j] = matrix[j][i] = e
        for i,j in edges(4):
            s,t = [v for v in range(4) if v not in (i,j)]
            a,b = ds[i],ds[j]
            first = matrix[i][s]+2*matrix[j][s]
            second = matrix[i][t]+2*matrix[j][t]
            charge['moment',a,b,matrix[i][j],attachment_pair(a,b,first,second)] += 1
        for v in range(4):
            T = [u for u in range(4) if u!=v]
            ds3 = tuple(ds[u] for u in T)
            bits3 = tuple(matrix[u][w] for u,w in combinations(T,2))
            tri = (ds3,canonical(ds3,bits3))
            charge['extension',tri,ds[v]] += 1
            if all(matrix[u][v] for u in T):
                charge['link4',ds[v],sum(bits3)] += 1
            for u in T:
                if matrix[v][u]:
                    charge['end4',tri,ds[u],sum(matrix[u][w] for w in T)] += 1
            for u,w in combinations(T,2):
                if matrix[v][u] and matrix[v][w]:
                    k = next(k for k in T if k not in (u,w))
                    charge['capacity',tri,ds[u],ds[w],matrix[u][w],matrix[u][k]*matrix[w][k]] += 1
        columns.append((bits,charge))
    return columns


def build(h,with_meta=False):
    meta = []
    old,rhs,limits = three.system(h,meta)
    new = defaultdict(Counter)
    n = {d:v for d,v in zip(range(7,11),h) if v}
    order = sum(h)
    for j,key in enumerate(meta):
        if key[0]=='pair':
            _,a,b,red,k = key
            sizes = (order-2-a-b+2*red+k,a-red-k,b-red-k,k)
            for x,y in combinations_with_replacement(range(4),2):
                multiplicity = comb(sizes[x],2) if x==y else sizes[x]*sizes[y]
                new['moment',a,b,red,attachment_pair(a,b,x,y)][j] -= multiplicity
        elif key[0]=='profile':
            new['profile4',key[1],key[2]][j] -= 1
        elif key[0]=='triple':
            _,ds,bits = key
            tri = (ds,canonical(ds,bits))
            for d in n:
                new['extension',tri,d][j] -= n[d]-ds.count(d)
            mat = [[0]*3 for _ in ds]
            for (u,v),e in zip(edges(3),bits):
                mat[u][v] = mat[v][u] = e
            for u in range(3):
                r = sum(mat[u])
                new['end4',tri,ds[u],r][j] -= ds[u]-r
            for u,v in edges(3):
                w = 3-u-v
                a,b,r,used = ds[u],ds[v],mat[u][v],mat[u][w]*mat[v][w]
                cap = 2 if r else a+b-order+11
                new['capacity',tri,a,b,r,used][j] -= cap-used

    for d in n:
        for sig,motifs in shapes(d):
            j = len(limits)
            limits.append(n[d])
            meta.append(('shape',d,sig,motifs))
            new['profile4',d,sig][j] += 1
            for k,val in enumerate(motifs):
                new['link4',d,k][j] -= val
    for ds in combinations_with_replacement(n,4):
        upper = prod(comb(n[d],k) for d,k in Counter(ds).items())
        if upper==0:
            continue
        for bits,terms in quartet_columns(ds):
            j = len(limits)
            limits.append(upper)
            meta.append(('quartet',ds,bits))
            for key,v in terms.items():
                new[key][j] += v
    for key in sorted(new,key=str):
        row = new[key]
        if key[0]=='capacity':
            j = len(limits)
            limits.append(3*order*comb(order,3))
            meta.append(('slack',len(old)))
            row[j] = 1
        old.append(row)
        rhs.append(0)
    return (old,rhs,limits,meta) if with_meta else (old,rhs,limits)


def control(adj):
    """Evaluate every integer equation on the actual graph counts."""
    deg = list(map(len,adj))
    n = Counter(deg)
    h = tuple(n[d] for d in range(7,11))
    assert sum(h)==len(adj)
    vals = Counter()
    for u,N in enumerate(adj):
        d = deg[u]
        sig,motifs = neighborhood_info(tuple(N),adj)
        vals['shape',d,sig,motifs] += 1
        vals['profile',d,sig] += 1
        vals['composition',d,tuple(sum(deg[v]==a for v in N) for a in sorted(n))] += 1
    vertices = sorted(range(len(adj)),key=lambda v:(deg[v],v))
    for u,v in combinations(vertices,2):
        vals['pair',deg[u],deg[v],int(v in adj[u]),len(adj[u]&adj[v])] += 1
    for size in (3,4):
        for T in combinations(vertices,size):
            ds = tuple(deg[u] for u in T)
            bits = graph_bits(T,adj)
            key = ('triple',ds,bits) if size==3 else ('quartet',ds,canonical(ds,bits))
            vals[key] += 1
    rows,b,limits,meta = build(h,True)
    assert set(vals)<=set(meta)
    x = [vals[key] for key in meta]
    residual = [target-sum(x[j]*v for j,v in row.items()) for row,target in zip(rows,b)]
    for j,key in enumerate(meta):
        if key[0]=='slack':
            x[j] = residual[key[1]]
            residual[key[1]] = 0
    assert not any(residual) and all(0<=v<=u for v,u in zip(x,limits))
    return len(rows)


def main():
    resources = restrict(memory_mib=640,minimum_mib=200)
    print('local resources',resources,flush=True)
    graph = json.loads(Path('certificates/seed24.json').read_text())
    adj = [set() for _ in range(graph['n'])]
    for u,v in graph['red_edges']:
        adj[u].add(v)
        adj[v].add(u)
    checked = [control(adj),control([N-{23} for N in adj[:23]])]
    print('actual graph counts passed at 24 and 23 vertices',checked,flush=True)
    todo = json.loads(Path('theory/open-degree-270.json').read_text())['counts']
    assert len(todo)==len(set(map(tuple,todo)))==270
    # Sparse degree supports have smaller systems. Within each support try
    # cases with more degree-seven vertices first.
    todo.sort(key=lambda h:(sum(bool(x) for x in h),-h[0],-h[1],h))
    folder = (Path.home()/'.local/share/openresearch/files/book-ramsey/theory-certificates'
              /'degree-four'/os.environ['ORX_RUN_ID'])
    folder.mkdir(parents=True)
    output = folder/'histograms.json'
    result = []
    start = time.monotonic()
    for h in todo:
        if time.monotonic()-start>=300 or free_bytes()<RESERVE:
            break
        rec = three.screen(h,builder=build,seconds=3.0)
        if rec['status']=='excluded':
            assert three.exact_gap(*build(h),rec['weights'])==rec['gap']>0
        result.append(dict(counts=h,**rec))
        if len(result)%10==0:
            output.write_text(json.dumps(result))
    output.write_text(json.dumps(result))
    excluded = sum(r['status']=='excluded' for r in result)
    print('coverage',dict(Counter(r['status'] for r in result)),'unvisited',len(todo)-len(result),flush=True)
    print('::orx:: '+json.dumps(dict(phase='completion',step=len(result),of=len(todo),
        m=dict(certified_histograms=excluded,unresolved=len(todo)-excluded))),flush=True)


if __name__=='__main__':
    for rec in json.loads(Path(sys.argv[1]).read_text()):
        if rec['status']=='excluded':
            assert three.exact_gap(*build(rec['counts']),rec['weights'])==rec['gap']>0
