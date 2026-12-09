"""Joint attachment and degree constraints for four degree-seven vertices."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod
from pathlib import Path
import json
import os
import sys
import time

from exact.local_driver import RESERVE, free_bytes, restrict
from theory import degree_triples as tri


def transform(m,p):
    return sum(1<<p[i] for i in range(4) if m>>i&1)


def designs():
    for parts in ((1,1,1,1),(2,1,1),(2,2),(3,1),(4,)):
        start = 0
        rows = []
        for s in parts:
            block = ((1<<s)-1)<<start
            rows.extend(block^(1<<i) for i in range(start,start+s))
            start += s
        autos = [p for p in permutations(range(4))
                 if all(transform(r,p)==rows[p[i]] for i,r in enumerate(rows))]
        # Pair capacities left for high common neighbors. Blue pairs of
        # degree-seven vertices have common red degree zero.
        cap = {(1<<i)|(1<<j):(2 if rows[i]>>j&1 else 0)-(rows[i]&rows[j]).bit_count()
               for i,j in combinations(range(4),2)}
        multi = [m for m in range(16) if m.bit_count()>=2]
        uppers = [min(v for key,v in cap.items() if m&key==key) for m in multi]
        seen = set()
        for vector in product(*(range(k+1) for k in uppers)):
            masks = [0]*16
            for m,v in zip(multi,vector):
                masks[m] = v
            if any(sum(masks[m] for m in multi if m&key==key)>v for key,v in cap.items()):
                continue
            for i in range(4):
                masks[1<<i] = 7-rows[i].bit_count()-sum(masks[m] for m in multi if m>>i&1)
            masks[0] = 21-sum(masks)
            if min(masks)<0:
                continue
            key = min(tuple(masks[transform(m,p)] for m in range(16)) for p in autos)
            if key not in seen:
                seen.add(key)
                yield tuple(rows),key


def model(h,low,masks,triples,actual=None):
    metadata = []
    base,rhs,limits = tri.system(h,metadata)
    x = [] if actual is None else [actual[k] for k in metadata]
    rows = defaultdict(Counter)
    targets = {}
    grades = [d for d in (8,9,10) if h[d-7]]
    offset = sum(h)-11
    active = [m for m,k in enumerate(masks) if k]
    types = list(product(active,grades))
    def var(limit,key):
        limits.append(limit)
        if actual is not None:
            x.append(actual[key])
        return len(limits)-1
    # Tie actual global pair/codegree populations to the marked counts.
    for j,col in enumerate(metadata):
        if col[0]=='pair':
            rows['global',*col[1:]][j] -= 1
    internal = Counter()
    for i,j in combinations(range(4),2):
        red = (low[i]>>j)&1
        common = (low[i]&low[j]).bit_count()+sum(masks[m] for m in active if (m>>i&m>>j&1))
        key = ('global',7,7,red,common)
        targets[key] = targets.get(key,0)-1
        for u in (i,j):
            internal[u] += common
            if red:
                key = ('lowlink',u,common)
                targets[key] = targets.get(key,0)-1
    for i in range(4):
        # Sum of actual codegrees at root i equals the degree-minus-one
        # sum at its red neighbors, including the other low vertices.
        targets['lowtotal',i] = 6*low[i].bit_count()-internal[i]
        targets['lowprofile',i] = 1
        for sig in tri.SIGNATURES[7]:
            j = var(1,('lowprofile',i,sig))
            rows['lowprofile',i][j] = 1
            for k,v in enumerate(sig):
                rows['lowlink',i,k][j] -= v
    for M,d in types:
        t = (M,d)
        j = var(min(masks[M],h[d-7]),('type',t))
        rows['masks',M][j] = rows['degrees',d][j] = 1
        targets['masks',M] = masks[M]
        targets['degrees',d] = h[d-7]
        rows['outdeg',t][j] -= d-M.bit_count()
        # Total codegree sum around this exterior vertex. A red low
        # neighbor contributes six to the required sum.
        rows['outtotal',t][j] -= 6*M.bit_count()
        for n in active:
            rows['others-mask',t,n][j] -= masks[n]-(n==M)
        for a in grades:
            rows['others-degree',t,a][j] -= h[a-7]-(a==d)
        for i in range(4):
            red = M>>i&1
            if red:
                rows['lowtotal',i][j] -= d-1
            fixed = (M&low[i]).bit_count()
            rows['lowpair',t,i][j] -= 1
            rows['lowpages',t,i][j] -= fixed
            for common in range(fixed,(2 if red else 7+d-offset)+1):
                k = var(min(masks[M],h[d-7]),('marked',i,t,common))
                rows['lowpair',t,i][k] += 1
                rows['lowpages',t,i][k] += common
                rows['global',7,d,red,common][k] += 1
                rows['lowtotal',i][k] += common
                rows['outtotal',t][k] += common
                if red:
                    rows['lowlink',i,common][k] += 1
    for t,u in combinations_with_replacement(types,2):
        M,d = t
        N,a = u
        upper = comb(masks[M],2) if M==N else masks[M]*masks[N]
        upper = min(upper,comb(h[d-7],2) if d==a else h[d-7]*h[a-7])
        if not upper:
            continue
        fixed = (M&N).bit_count()
        for red in (0,1):
            for common in range(fixed,(2 if red else a+d-offset)+1):
                j = var(upper,('outsidepair',t,u,red,common))
                rows['global',min(a,d),max(a,d),red,common][j] += 1
                for own,other in ((t,u),(u,t)):
                    P,b = own
                    Q,c = other
                    rows['others-mask',own,Q][j] += 1
                    rows['others-degree',own,c][j] += 1
                    rows['outdeg',own][j] += red
                    rows['outtotal',own][j] += common-red*(c-1)
                    if red:
                        for i in range(4):
                            rows['lowpages',own,i][j] -= Q>>i&1
                    if triples:
                        rows['ext-end',M,N,red,P][j] -= b-P.bit_count()-red
                if triples:
                    rows['ext-common',M,N,red][j] -= common-fixed
                    for P in active:
                        rows['ext-third',M,N,red,P][j] -= masks[P]-(P==M)-(P==N)
    if triples:
        for ds in combinations_with_replacement(active,3):
            upper = prod(comb(masks[m],c) for m,c in Counter(ds).items())
            if not upper:
                continue
            for bits in product((0,1),repeat=3):
                j = var(upper,('outsidetriple',ds,bits))
                colors = dict(zip(tri.PAIRS,bits))
                for (u,v),red in colors.items():
                    w = 3-u-v
                    M,N,P = ds[u],ds[v],ds[w]
                    uw = colors[tuple(sorted((u,w)))]
                    vw = colors[tuple(sorted((v,w)))]
                    rows['ext-third',M,N,red,P][j] += 1
                    rows['ext-common',M,N,red][j] += uw*vw
                    rows['ext-end',M,N,red,M][j] += uw
                    rows['ext-end',M,N,red,N][j] += vw
    for key in sorted(set(rows)|set(targets),key=str):
        if actual is not None:
            value = sum(v*x[j] for j,v in rows[key].items())
            assert value==targets.get(key,0),(key,value,targets.get(key,0))
        base.append(rows[key])
        rhs.append(targets.get(key,0))
    if actual is not None:
        assert len(x)==len(limits) and all(0<=v<=u for v,u in zip(x,limits))
        assert all(sum(v*x[j] for j,v in row.items())==b for row,b in zip(base,rhs))
    return base,rhs,limits


def control():
    # Deleting two vertices with four common red neighbors from the actual
    # 9-regular witness produces exactly four degree-seven vertices.
    graph = json.loads(Path('certificates/seed24.json').read_text())
    adj = [set() for _ in range(24)]
    for u,v in graph['red_edges']:
        adj[u].add(v)
        adj[v].add(u)
    u,v = next((u,v) for u,v in combinations(range(24),2) if len(adj[u]&adj[v])==4)
    keep = sorted(set(range(24))-{u,v})
    low = [x for x in keep if len(adj[x].intersection(keep))==7]
    assert len(low)==4
    bits = lambda x: sum(1<<i for i,w in enumerate(low) if w in adj[x])
    masks = Counter(bits(x) for x in keep if x not in low)
    mult = tuple(masks[i] for i in range(16))
    degrees = Counter(len(adj[x].intersection(keep)) for x in keep)
    h = [degrees[d] for d in range(7,11)]
    adj = [N.intersection(keep) for N in adj]
    ds = {x:len(adj[x]) for x in keep}
    actual = Counter()
    for x in keep:
        inside = Counter(len(adj[x]&adj[y]) for y in adj[x])
        sig = tuple(inside[i] for i in range(3))
        actual['profile',ds[x],sig] += 1
        actual['composition',ds[x],tuple(sum(ds[y]==d for y in adj[x]) for d in sorted(degrees))] += 1
        if x in low:
            actual['lowprofile',low.index(x),sig] += 1
        else:
            actual['type',(bits(x),ds[x])] += 1
    for a,b in combinations(keep,2):
        red = int(b in adj[a])
        common = len(adj[a]&adj[b])
        actual['pair',min(ds[a],ds[b]),max(ds[a],ds[b]),red,common] += 1
        if a not in low and b not in low:
            t,w = sorted(((bits(a),ds[a]),(bits(b),ds[b])))
            actual['outsidepair',t,w,red,common] += 1
        elif (a in low)!=(b in low):
            i,z = (a,b) if a in low else (b,a)
            actual['marked',low.index(i),(bits(z),ds[z]),common] += 1
    for fn,vertices,label in ((ds.get,keep,'triple'),(bits,[x for x in keep if x not in low],'outsidetriple')):
        for T in combinations(sorted(vertices,key=lambda x:(fn(x),x)),3):
            actual[label,tuple(map(fn,T)),tuple(int(y in adj[x]) for x,y in combinations(T,2))] += 1
    rows,_,_ = model(h,list(map(bits,low)),mult,True,actual)
    return u,v,h,len(rows)


def replay(folder):
    catalogue = list(designs())
    assert json.loads(json.dumps(catalogue))==json.loads((folder/'designs.json').read_text())
    seen = set()
    for r in json.loads((folder/'cases.json').read_text()):
        key = tuple(r['h']),r['design']
        assert key not in seen
        seen.add(key)
        if r['status']=='excluded':
            system = model(r['h'],*catalogue[r['design']],r['triples'])
            assert tri.exact_gap(*system,r['weights'])==r['gap']>0


def main():
    resources = restrict(memory_mib=600,minimum_mib=185)
    print('local resources',resources,flush=True)
    print('22-vertex control passed',control(),flush=True)
    hs = json.loads(Path('theory/four-sevens-input.json').read_text())
    assert len(hs)==10 and all(h[0]==4 and sum(h)==25 for h in hs)
    catalogue = list(designs())
    print('low clique designs',len(catalogue),flush=True)
    folder = (Path.home()/'.local/share/openresearch/files/book-ramsey/theory-certificates'
              /'four-sevens'/os.environ['ORX_RUN_ID'])
    folder.mkdir(parents=True)
    (folder/'designs.json').write_text(json.dumps(catalogue))
    out = folder/'cases.json'
    result = []
    tot = len(hs)*len(catalogue)
    start = time.monotonic()
    for h,idx in product(hs,range(len(catalogue))):
        if free_bytes()<RESERVE or time.monotonic()-start>240:
            break
        low,masks = catalogue[idx]
        for strong in (False,True):
            def builder(hist):
                return model(hist,low,masks,strong)
            rec = tri.screen(h,builder=builder,seconds=1.25)
            if rec['status']=='excluded':
                assert tri.exact_gap(*builder(h),rec['weights'])==rec['gap']>0
                break
        result.append(dict(h=h,design=idx,triples=strong,**rec))
        if len(result)%10==0:
            out.write_text(json.dumps(result))
    out.write_text(json.dumps(result))
    covered = Counter(tuple(r['h']) for r in result if r['status']=='excluded')
    eliminated = sum(v==len(catalogue) for v in covered.values())
    print('coverage',dict(Counter(r['status'] for r in result)),'unvisited',tot-len(result),
          'histograms excluded',eliminated,flush=True)
    print('::orx:: '+json.dumps(dict(phase='completion',step=len(result),of=tot,
          m=dict(certified_histograms=eliminated,unresolved=10-eliminated))),flush=True)


if __name__=='__main__':
    replay(Path(sys.argv[1]))
