"""Prune rooted 25-vertex colorings with red degree 12.

Each red neighbor of the root has at most two red neighbors inside S. Hence
the red graph on S is a disjoint union of paths (including singletons) and
cycles of length >=3, uniquely determined by the component multiset.

For each outside vertex, an attachment mask records its red adjacencies to S.
Every feasible extension uses twelve masks, with repetitions allowed. Each
row in the LP bounds total charges incurred by those masks at a vertex/edge
in S. Rows with equal local descriptors are summed. Positive integer weights
separating every individual mask exclude every multiset of twelve.
"""
from itertools import combinations
from pathlib import Path
import json
import os
import time


def profiles(d, start=0):
    components = [(s,t) for s in range(1,13) for t in ('P','C') if t=='P' or s>=3]
    if not d:
        yield []
        return
    for i,(size,kind) in enumerate(components[start:], start):
        if size > d:
            break
        for rest in profiles(d-size,i):
            yield [(size,kind)]+rest


def adjacency(profile):
    neighbors = [0]*12
    start = 0
    for size, kind in profile:
        edges = [(u,u+1) for u in range(start,start+size-1)]
        if kind=='C':
            edges.append((start,start+size-1))
        for u,v in edges:
            neighbors[u] |= 1<<v
            neighbors[v] |= 1<<u
        start += size
    return neighbors


def check(profile, masks, red, bit_counts):
    import numpy as np
    from scipy.optimize import linprog

    full = (1<<12)-1
    nbr = adjacency(profile)
    degree = [v.bit_count() for v in nbr]
    e = sum(degree)//2
    triangles = sum((k,t)==(3,'C') for k,t in profile)
    # At d=12 the 12 external vertices contribute at least 12(2e-10).
    # The weighted capacity of S is 17e-30-3i-3t.
    gap = 7*e-90+3*degree.count(0)+3*triangles
    if gap>0:
        return dict(reason='hand',gap=gap)
    # The blue root--outside spine forces >=2 red neighbors among the
    # eleven other outside vertices. Total red degree is at most 12.
    valid = bit_counts[masks] <= 10
    groups = {}

    def add(key,cap,charge):
        if key not in groups:
            groups[key]=[0,np.zeros(len(masks),dtype=np.int16)]
        groups[key][0]+=cap
        groups[key][1]+=charge

    # Vertices in paths of equal length and distance to the nearer endpoint
    # are equivalent. Record a finer classification than internal degree.
    component = []
    for size,kind in profile:
        for j in range(size):
            pos = min(j,size-1-j) if kind=='P' else 0
            component.append(f'{kind}{size}.{pos}')
    for u in range(12):
        # Root and its internal red neighbors already use these degree slots.
        add(f'd-{component[u]}',11-degree[u],red[u])
        # Blue spine from the outside vertex to u must already pass inside S.
        potential = full ^ ((1<<u) | nbr[u])
        valid &= red[u] | (bit_counts[(~masks)&potential] <= 9)
    for u,v in combinations(range(12),2):
        edge = (nbr[u]>>v)&1
        if edge:
            # The root itself is also a red page.
            cap = 1-(nbr[u]&nbr[v]).bit_count()
            charge = red[u]&red[v]
        else:
            used = (full & ~(nbr[u]|nbr[v]|(1<<u)|(1<<v))).bit_count()
            cap = 9-used
            charge = (~red[u]) & (~red[v])
        if cap<0:
            return dict(reason='internal',edge=[u,v],cap=cap)
        if cap==0:
            valid &= ~charge
        a,b=sorted((component[u],component[v]))
        add(f'e{edge}-{a}-{b}-{cap}',cap,charge)
    if not valid.any():
        return dict(reason='no_mask')
    keys=sorted(groups)
    # A multiset of 12 actual masks would have average score <=0 in each row.
    costs=np.stack([12*groups[k][1][valid]-groups[k][0] for k in keys],axis=1)
    costs=np.unique(costs,axis=0)
    # Solve a small relaxation on selected cost vectors. Each positive claim
    # is then tested on ALL distinct vectors with integer arithmetic.
    selected=[0]
    rounds=0
    while rounds<80:
        rounds+=1
        a=costs[selected,:]
        res=linprog([0]*len(keys)+[-1], A_ub=np.column_stack((-a,np.ones(len(a)))),
                    b_ub=np.zeros(len(a)), A_eq=[[1]*len(keys)+[0]], b_eq=[1],
                    bounds=[(0,None)]*len(keys)+[(None,None)],method='highs',
                    options={'threads':1,'time_limit':1})
        if not res.success or res.x[-1]<=1e-9:
            break
        w=np.maximum(0,np.rint(res.x[:-1]*10**7)).astype(np.int64)
        scores=costs@w
        if scores.min()>0:
            return dict(reason='weighted',weights={k:int(i) for k,i in zip(keys,w) if i},
                        minimum=int(scores.min()),patterns=int(sum(valid)))
        idx=int(np.argmin(scores))
        if idx in selected:
            break
        selected.append(idx)
    return dict(reason='open',patterns=int(sum(valid)))


def main():
    from theory.local_limits import limit_process
    limit_process(cpu_index=-2)
    for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
        os.environ[key]='1'
    import numpy as np
    from collections import Counter
    masks=np.arange(1<<12)
    red=[((masks>>u)&1).astype(bool) for u in range(12)]
    counts=np.array([int(x).bit_count() for x in masks])
    todo=list(profiles(12))
    start=time.monotonic()
    output={}
    for profile in todo:
        if time.monotonic()-start>240:
            break
        key=' '.join(f'{t}{s}' for s,t in profile)
        output[key]=check(profile,masks,red,counts)
    summary=Counter(r['reason'] for r in output.values())
    print(json.dumps(dict(n=25,degree=12,profile_total=len(todo),examined=len(output),
                          counts=summary)),flush=True)
    Path('degree12-profiles.json').write_text(json.dumps(output),encoding='utf-8')
    print('::orx:: '+json.dumps(dict(phase='profiles',step=len(output),of=len(todo),
          m={'profiles_examined':len(output),'profiles_left':len(todo)-len(output)+summary['open']})),flush=True)
