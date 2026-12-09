"""Enumerate all low blocks and all crossing incidences in the x=5 case."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from time import monotonic
import json
from theory.seven_low import search

L=range(5)
PAIRS=list(combinations(L,2))
BIG=[m for m in range(32) if 3<=m.bit_count()<=4]


def transform(m,p):
    return sum(((m>>i)&1)<<p[i] for i in L)


def low_blocks():
    seen=set()
    for mask in range(1<<10):
        rows=[0]*5
        for b,(i,j) in enumerate(PAIRS):
            if mask>>b&1:
                rows[i]|=1<<j
                rows[j]|=1<<i
        key=tuple(rows)
        if key in seen:
            continue
        degree=[v.bit_count() for v in rows]
        if min(degree)<2 or degree.count(2)<2*degree.count(4):
            continue
        if any((rows[i]&rows[j]).bit_count()>2 for i,j in PAIRS):
            continue
        maps=[]
        for p in permutations(L):
            target=[0]*5
            for i in L:
                target[p[i]]=transform(rows[i],p)
            seen.add(tuple(target))
            if tuple(target)==key:
                maps.append([transform(m,p) for m in range(32)])
        yield rows,maps


def large_columns(budget, start=0):
    yield ()
    for k in range(start,len(BIG)):
        mask=BIG[k]
        cost=1 if mask.bit_count()==3 else 3
        if cost<=budget:
            for tail in large_columns(budget-cost,k):
                yield (mask,)+tail


def designs(rows,maps):
    degree=[r.bit_count() for r in rows]
    total_budget=degree.count(2)-2*degree.count(4)
    pair_room=[2-(rows[i]&rows[j]).bit_count() for i,j in PAIRS]
    choices=[range(1+c) if min(degree[i],degree[j])>2 else (0,)
             for (i,j),c in zip(PAIRS,pair_room)]
    seen=set()
    for gaps in product(*choices):
        budget=total_budget-sum(gaps)
        if budget<0:
            continue
        # Total unused codegree capacity for each low vertex across ALL
        # its incident spines is 1-5+2*k; subtract the low-low portion.
        left=[2*k-4 for k in degree]
        for (i,j),g in zip(PAIRS,gaps):
            left[i]-=g
            left[j]-=g
        if min(left)<0:
            continue
        for large in large_columns(budget):
            cols=list(large)
            for (i,j),c,g in zip(PAIRS,pair_room,gaps):
                pair=(1<<i)|(1<<j)
                a=c-g-sum(mask&pair==pair for mask in large)
                if a<0:
                    break
                cols.extend([pair]*a)
            else:
                for i in L:
                    a=8-degree[i]-sum(mask>>i&1 for mask in cols)
                    if a<0:
                        break
                    cols.extend([1<<i]*a)
                else:
                    if len(cols)>20:
                        continue
                    cols.extend([0]*(20-len(cols)))
                    key=tuple(sorted(cols))
                    if key in seen:
                        continue
                    seen.update(tuple(sorted(mp[c] for c in key)) for mp in maps)
                    yield key,left


def options(rows,columns,left):
    # Meet in the middle on the 20-bit exterior row. Three bits suffice
    # for each low intersection count because each low point has at most
    # six exterior neighbors. There is no carry between the digits.
    keys=[(1<<15)+sum(((c>>i)&1)<<(3*i) for i in L) for c in columns]
    def sums(vals):
        ss=[0]
        for v in vals:
            ss.extend([q+v for q in ss])
        return ss
    first=sums(keys[:10])
    second={}
    for m,v in enumerate(sums(keys[10:])):
        second.setdefault(v,[]).append(m<<10)
    cache={}
    domains=[]
    for z,c in enumerate(columns):
        if c not in cache:
            hi=[3-(c>>i&1)-(rows[i]&c).bit_count() for i in L]
            if min(hi)<0:
                return []
            candidates=[]
            targets=product(*(range(max(0,v-s),v+1) for v,s in zip(hi,left)))
            for v in targets:
                goal=((9-c.bit_count())<<15)+sum(number<<(3*i) for i,number in enumerate(v))
                for m,value in enumerate(first):
                    found=second.get(goal-value)
                    if found:
                        candidates.extend(m|n for n in found)
            cache[c]=candidates
        ds=[m for m in cache[c] if not (m>>z&1)]
        if not ds:
            return []
        domains.append(ds)
    return domains


def main():
    from theory.local_limits import limit_process
    from verifier import evaluate
    limit_process(cpu_index=-2)
    deadline=monotonic()+240
    # Catalog formation is independent of the per-design completion cutoff.
    catalog=[(rows,list(designs(rows,maps))) for rows,maps in low_blocks()]
    catalog.sort(key=lambda item:len(item[1]))
    print('catalog',[(r,len(d)) for r,d in catalog],flush=True)
    results=[]
    coverage=[]
    witness=False
    for block_index,(rows,cases) in enumerate(catalog):
        record=Counter()
        now=monotonic()
        block_deadline=now+(deadline-now)/(len(catalog)-block_index)
        eliminated=[]
        for design_index,(columns,left) in enumerate(cases):
            if monotonic()>=block_deadline:
                break
            ds=options(rows,columns,left)
            if not ds:
                record['empty']+=1
                eliminated.append(design_index)
                continue
            try:
                solution=search(ds,columns,min(block_deadline,monotonic()+0.25),record)
            except TimeoutError:
                record['unfinished']+=1
                continue
            if solution is None:
                record['inconsistent']+=1
                eliminated.append(design_index)
                continue
            edges=[(i,j) for i,j in PAIRS if rows[i]>>j&1]
            edges.extend((i,5+j) for j,c in enumerate(columns) for i in L if c>>i&1)
            edges.extend((i+5,j+5) for i,j in combinations(range(20),2) if solution[i]>>j&1)
            graph=dict(n=25,red_edges=edges)
            assert evaluate(graph)['violated_spines']==0
            Path('witness25.json').write_text(json.dumps(graph),encoding='utf-8')
            witness=True
            break
        remaining=len(cases)-record['empty']-record['inconsistent']
        summary=dict(low=rows,designs=len(cases),remaining=remaining,**record)
        print(json.dumps(summary),flush=True)
        results.append(summary)
        coverage.append(dict(low=rows,eliminated=eliminated))
        if witness:
            break
    sizes=sum(len(cases) for _,cases in catalog)
    removed=sum(r.get('empty',0)+r.get('inconsistent',0) for r in results)
    Path('five-low-summary.json').write_text(json.dumps(results),encoding='utf-8')
    Path('five-low-coverage.json').write_text(json.dumps(coverage),encoding='utf-8')
    print('::orx:: '+json.dumps(dict(phase='completion',step=1,of=1,
          m={'incidences':sizes,'remaining':sizes-removed,'witness':int(witness),
             'exhausted':int(sizes==removed)})),flush=True)
