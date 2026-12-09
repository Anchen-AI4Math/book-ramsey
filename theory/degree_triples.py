"""Histogram-specific degree-coloured triple count inequalities for K25."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from pathlib import Path
import json
import os
import sys
import time

from exact.local_driver import RESERVE, free_bytes, restrict
from theory.neighborhood_profiles import adjacency, profiles


MAXIMUM_PROFILES = ("P1 P1 P1 C7", "P1 P1 C8", "P1 P2 C7", "P1 C9",
                    "P2 P2 P2 P2 P2", "P2 P2 P2 P4", "P2 C8", "C10")
PAIRS = ((0,1),(0,2),(1,2))


def signatures(d):
    choices = profiles(d) if d != 10 else (
        [(int(part[1:]),part[0]) for part in text.split()] for text in MAXIMUM_PROFILES)
    result = set()
    for profile in choices:
        degrees = [mask.bit_count() for mask in adjacency(profile)]
        result.add(tuple(degrees.count(i) for i in range(3)))
    return sorted(result)


SIGNATURES = {d:signatures(d) for d in range(7,11)}


def system(histogram, metadata=None):
    n = {i+7:q for i,q in enumerate(histogram) if q}
    offset = sum(histogram)-11
    rows = defaultdict(Counter)
    rhs = {}
    limits = []

    def variable(cap, kind):
        limits.append(cap)
        if metadata is not None:
            metadata.append(kind)
        return len(limits)-1

    for a,b in combinations_with_replacement(n,2):
        total = comb(n[a],2) if a==b else n[a]*n[b]
        rhs['pairs',a,b] = total
        if not total:
            continue
        for red in (0,1):
            # A blue pair has at most nine common blue neighbors. Its common
            # red count is the common blue count plus a+b-23.
            for common in range((2 if red else a+b-offset)+1):
                j = variable(total,('pair',a,b,red,common))
                pair = (a,b,red)
                rows['pairs',a,b][j] = 1
                for d,other in ((a,b),(b,a)):
                    if red:
                        rows['degree',d][j] += 1
                        rows['link',d,common][j] += 1
                        rows['neighbor',d,other][j] += 1
                    rows['end',pair,d][j] -= d-red
                rows['pages',pair][j] -= common
                for c in n:
                    rows['third',pair,c][j] -= n[c]-(c==a)-(c==b)
    for d in n:
        rhs['degree',d] = d*n[d]
        rhs['roots',d] = n[d]
        for sig in SIGNATURES[d]:
            j = variable(n[d],('profile',d,sig))
            rows['roots',d][j] = 1
            for common, count in enumerate(sig):
                rows['link',d,common][j] -= count
        rhs['compositions',d] = n[d]
        slots = {a:n[a]-(a==d) for a in n}
        max_red_sum = max(s[1]+2*s[2] for s in SIGNATURES[d])
        # Each individual root contributes one integer neighbor composition.
        # Its red codegrees sum to twice its link edge count, and its blue
        # pairs contribute at most d+a-14 apiece.
        for vector in product(*(range(min(d,t)+1) for t in slots.values())):
            if sum(vector)!=d:
                continue
            k = dict(zip(n,vector))
            total = sum(k[a]*(a-1) for a in n)
            blue_cap = sum((slots[a]-k[a])*(d+a-offset) for a in n)
            if total>max_red_sum+blue_cap:
                continue
            j = variable(n[d],('composition',d,vector))
            rows['compositions',d][j] += 1
            for a in n:
                rows['neighbor',d,a][j] -= k[a]
            for a,b in combinations_with_replacement(n,2):
                rows['wedges',d,a,b][j] -= comb(k[a],2) if a==b else k[a]*k[b]
    for degrees in combinations_with_replacement(n,3):
        total = prod(comb(n[d],k) for d,k in Counter(degrees).items())
        if not total:
            continue
        for bits in product((0,1),repeat=3):
            j = variable(total,('triple',degrees,bits))
            colors = dict(zip(PAIRS,bits))
            for (u,v),red in colors.items():
                w = 3-u-v
                a,b,c = degrees[u],degrees[v],degrees[w]
                pair = (a,b,red)
                rows['third',pair,c][j] += 1
                uw = colors[tuple(sorted((u,w)))]
                vw = colors[tuple(sorted((v,w)))]
                rows['end',pair,a][j] += uw
                rows['end',pair,b][j] += vw
                rows['pages',pair][j] += uw*vw
                if uw and vw:
                    rows['wedges',c,a,b][j] += 1
    # Assign actual vertices of tied degree increasing labels within each
    # triple. Counts by endpoint degree sum both endpoints when a=b.
    for key in rhs:
        rows[key]
    names = sorted(rows,key=str)
    return [rows[k] for k in names], [rhs.get(k,0) for k in names], limits


def exact_gap(rows, rhs, limits, weights):
    # For any true count vector 0<=x<=limits and Ax=b, w.b must lie
    # below the exact box maximum of w.A.x, for every signed integer w.
    coeff = [0]*len(limits)
    for i,w in weights:
        for j,c in rows[i].items():
            coeff[j] += w*c
    return sum(rhs[i]*w for i,w in weights)-sum(max(0,v)*u for v,u in zip(coeff,limits))


def cut_screen(h):
    """Cheapest neighbors for each fixed number of neighbors across a cut."""
    n = {d:k for d,k in zip(range(7,11),h) if k}
    degrees = list(n)
    size = 1 << len(degrees)
    intervals = {}
    for d in degrees:
        others = [a for a in degrees for _ in range(n[a]-(a==d))]
        max_red = max(b+2*c for _,b,c in SIGNATURES[d])
        cap = max_red + sum(a+d-14 for a in others)
        # A chosen neighbor of degree a consumes (a-1) + (a+d-14)
        # in the root's codegree bound, replacing a potential blue pair.
        for mask in range(1,size):
            weights = [[],[]]
            group = {a for i,a in enumerate(degrees) if mask >> i & 1}
            for a in others:
                weights[int(a in group)].append(2*a+d-15)
            allowed = []
            for k in range(max(0,d-len(weights[0])),min(d,len(weights[1]))+1):
                if sum(weights[0][:d-k])+sum(weights[1][:k])<=cap:
                    allowed.append(k)
            if not allowed:
                return dict(status='cut_excluded',root=d,group=mask)
            intervals[d,mask] = (min(allowed),max(allowed))
    for a in range(1,size):
        for b in range(1,size):
            if a&b:
                continue
            lo = sum(n[d]*intervals[d,b][0] for i,d in enumerate(degrees) if a >> i & 1)
            hi = sum(n[d]*intervals[d,a][1] for i,d in enumerate(degrees) if b >> i & 1)
            if lo>hi:
                return dict(status='cut_excluded',left=a,right=b,gap=lo-hi)
    return None


def screen(histogram, builder=system, seconds=1.5):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, hstack, vstack
    rows,rhs,limits = builder(histogram)
    entries = [(i,j,v) for i,row in enumerate(rows) for j,v in row.items() if v]
    ii,jj,data = zip(*entries)
    A = coo_matrix((data,(ii,jj)),shape=(len(rows),len(limits))).tocsr()
    # Minimize uniform equality error. Dual marginals from this phase yield
    # suggestions only. Every exclusion below is checked with Python integers.
    B = vstack([A,-A])
    B = hstack([B,-np.ones((B.shape[0],1))]).tocsr()
    result = linprog([0]*len(limits)+[1],A_ub=B,b_ub=rhs+[-b for b in rhs],
                     bounds=[(0,u) for u in limits]+[(0,None)],method='highs',
                     options={'threads':1,'time_limit':seconds})
    if not result.success:
        return dict(status='solver_limit')
    if result.fun < 1e-8:
        return dict(status='lp_open')
    y = result.ineqlin.marginals
    signed = y[:len(rows)] - y[len(rows):]
    for scale in (10**5,10**8,10**11):
        weights = [(i,round(float(v)*scale)) for i,v in enumerate(signed) if round(float(v)*scale)]
        gap = exact_gap(rows,rhs,limits,weights)
        if gap>0:
            return dict(status='excluded',weights=weights,gap=gap)
    return dict(status='rounding_open')


def replay(path):
    result = json.loads(Path(path).read_text())
    seen = set()
    for rec in result['histograms']:
        h = tuple(rec['counts'])
        assert h not in seen and len(h)==4 and min(h)>=0 and sum(h)==25 and h[-1]>0
        seen.add(h)
        if rec['status']=='excluded':
            gap = exact_gap(*system(h),rec['weights'])
            assert gap==rec['gap'] and gap>0
        elif rec['status']=='cut_excluded':
            assert dict(counts=list(h),**cut_screen(h))==rec
    print('integer replay',len(seen),'histograms checked')


def main():
    resources = restrict(memory_mib=384,minimum_mib=40)
    with_lp = resources['memory_limit_mib']>=180
    print('local resources',resources,'triple LP enabled',with_lp,flush=True)
    if with_lp:
        import warnings
        from scipy.optimize import OptimizeWarning
        warnings.filterwarnings('ignore',category=OptimizeWarning,message='Unrecognized options.*')
    todo = [(a,b,c,25-a-b-c) for a in range(25) for b in range(25-a)
            for c in range(25-a-b) if (a+c)%2==0 and a+b+c>0]
    # Start with histograms close to regularity, including potential
    # degree-9/10 completions; keep every unvisited histogram explicitly open.
    todo.sort(key=lambda h:(3*h[0]+2*h[1]+h[2],h))
    folder = (Path.home()/'.local/share/openresearch/files/book-ramsey/theory-certificates'
              /'degree-triples'/os.environ['ORX_RUN_ID'])
    folder.mkdir(parents=True)
    result = dict(target=len(todo),triple_lp=with_lp,histograms=[])
    output = folder/'histograms.json'
    start = time.monotonic()
    counts = Counter()
    print('candidate histograms',len(todo),flush=True)
    for h in todo:
        if time.monotonic()-start>210 or free_bytes()<RESERVE:
            break
        row = cut_screen(h)
        if row is None:
            row = screen(h) if with_lp else dict(status='cut_open')
        counts[row['status']]+=1
        result['histograms'].append(dict(counts=h,**row))
        if len(result['histograms'])%200==0:
            output.write_text(json.dumps(result))
    output.write_text(json.dumps(result))
    replay(output)
    print('summary',dict(counts),'unvisited',len(todo)-sum(counts.values()),flush=True)
    print('::orx:: '+json.dumps(dict(phase='completion',step=sum(counts.values()),
          of=len(todo),m=dict(certified_histograms=counts['excluded']+counts['cut_excluded'],
          unresolved=len(todo)-counts['excluded']-counts['cut_excluded']))),flush=True)


if __name__=='__main__':
    replay(sys.argv[1])
