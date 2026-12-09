"""Prune 25-vertex colorings rooted at a vertex of specified red degree.

Each red neighbor of the root has at most two red neighbors inside S. Hence
the red graph on S is a disjoint union of paths (including singletons) and
cycles of length >=3, uniquely determined by the component multiset.

For each outside vertex, an attachment mask records its red adjacencies to S.
Every feasible extension uses 24 minus the root degree masks, with repetitions allowed. Each
row in the LP bounds total charges incurred by those masks at a vertex/edge
in S. Rows with equal local descriptors are summed. Positive integer weights
separating every individual mask exclude every multiset of that size.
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
    neighbors = [0]*sum(s for s,_ in profile)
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


def check(profile, masks, red, bit_counts, js, minimum, maximum):
    import numpy as np
    from scipy.optimize import linprog

    nbr = adjacency(profile)
    d = len(nbr)
    t = 24-d
    full = (1<<d)-1
    degree = [v.bit_count() for v in nbr]
    e = sum(degree)//2
    triangles = sum((k,t)==(3,'C') for k,t in profile)
    from math import comb
    capacity=(3*d-19)*e+3*d+(11-d)*comb(d,2)-3*degree.count(0)-3*triangles
    gap=t*(2*e-10)-capacity
    if gap>0:
        return dict(reason='hand',gap=gap)
    red_size=bit_counts[masks]
    blue_size=d-red_size
    # On the blue root--outside spine, at most nine of the other t-1
    # outside vertices can be blue neighbors of the outside endpoint.
    valid = np.ones(len(masks),dtype=bool)
    groups = {}

    def add(key,cap,charge):
        if key not in groups:
            groups[key]=[0,np.zeros(len(masks),dtype=np.int32)]
        groups[key][0]+=cap
        groups[key][1]+=charge

    # Vertices in paths of equal length and distance to the nearer endpoint
    # are equivalent. Record a finer classification than internal degree.
    component = []
    for size,kind in profile:
        for j in range(size):
            pos = min(j,size-1-j) if kind=='P' else 0
            component.append(f'{kind}{size}.{pos}')
    internal_charge=np.zeros(len(masks),dtype=np.int32)
    for u in range(d):
        # Root and its internal red neighbors already use these degree slots.
        add(f'd-{component[u]}',maximum-1-degree[u],red[u])
        add(f'min-{component[u]}',1+degree[u]-minimum,-red[u].astype(int))
        # Blue spine from the outside vertex to u must already pass inside S.
        potential = full ^ ((1<<u) | nbr[u])
        valid &= red[u] | (bit_counts[(~masks)&potential] <= 9)
        inside = np.where(red[u],bit_counts[masks&nbr[u]],bit_counts[(~masks)&potential])
        # For the crossing spines incident on u, count pages first in S
        # and then in T. Write y for its blue degree into T. Twice the
        # monochromatic edge count within its two T-color classes is
        # sum_z (1-2*blue(u,z))*j_z + 2*C(y,2).
        bu=(~red[u]).astype(int)
        for a in range(max(0,t-maximum+1+degree[u]-1),min(t,t-minimum+1+degree[u])+1):
            add(f'X-{component[u]}@{a}',2*t+2*comb(a+1,2),
                inside+(1-2*bu)*js+(2*a-7)*bu)
    for u,v in combinations(range(d),2):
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
        internal_charge+=charge
        a,b=sorted((component[u],component[v]))
        add(f'e{edge}-{a}-{b}-{cap}',cap,charge)
    if not valid.any():
        return dict(reason='no_mask')
    # Let J be the red graph on T. For z in T let j be its degree in J,
    # and b the size of its blue mask in S. Summed monochromatic page
    # incidences for spines in T and pages in S equal
    # sum_z (d/2-b)*j + sum_{s in S} binom(blue_degree_into_T(s),2).
    # For the latter term apply binom(y,2) >= a*y-binom(a+1,2).
    max_j_term=js*(3*(t-1-js)+2*blue_size-6-d)
    min_j_term=js*(d-2*blue_size)
    # For each integer a, f(x)>=f(a)+(6a-62)(x-a) for integer x.
    # Apply the global Goodman bound exactly on v and T, and by these
    # supporting affine bounds on S. Each external degree is k_z+j_z.
    def goodman(x):
        return 3*x*x-65*x+336
    for a in range(minimum,maximum+1):
        slope=6*a-62
        base=goodman(d)+sum(goodman(a)+slope*(1+l-a) for l in degree)
        add(f'G@{a}',-base,goodman(red_size+js)+slope*red_size)
    for a in range(t):
        intercept=2*d*comb(a+1,2)
        # 3M(J) = 3*C(t,3) - 3/2 sum j(t-1-j). Blue T-spines
        # already have the root as one page and can use at most eight more.
        add(f'T@{a}',16*comb(t,2)-6*comb(t,3)+intercept,
            2*a*blue_size-max_j_term)
        # Each monochromatic crossing triangle gives exactly two pages
        # on crossing spines. The total cross budget is 9dt-7*red_edges.
        add(f'cross@{a}',9*d*t+intercept,
            2*internal_charge+min_j_term+2*a*blue_size+7*red_size)
    keys=sorted(groups)
    costs=np.stack([t*groups[k][1][valid]-groups[k][0] for k in keys],axis=1)
    costs=np.unique(costs,axis=0)
    # Solve a small relaxation on selected cost vectors. Each positive claim
    # is then tested on ALL distinct vectors with integer arithmetic.
    selected=[0]
    rounds=0
    while rounds<100:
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
        # Add several distinct offending patterns per solve.
        candidates=[int(i) for i in np.argsort(scores)[:16] if scores[i]<=0 and i not in selected]
        if not candidates:
            break
        selected.extend(candidates)
    return dict(reason='open',patterns=int(sum(valid)))


def main():
    from theory.local_limits import limit_process
    limit_process(cpu_index=-2)
    for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
        os.environ[key]='1'
    import numpy as np
    from collections import Counter
    start=time.monotonic()
    remaining=examined=0
    cases=[(D,d) for D,minimum in ((9,7),(10,6)) for d in range(minimum,D+1)]
    for maximum,d in cases:
        minimum=16-maximum
        t=24-d
        columns=[(mask,j) for mask in range(1<<d) for j in range(t-10,t)
                 if minimum<=j+mask.bit_count()<=maximum]
        masks=np.array([mask for mask,j in columns])
        js=np.array([j for mask,j in columns])
        red=[((masks>>u)&1).astype(bool) for u in range(d)]
        counts=np.array([x.bit_count() for x in range(1<<d)])
        todo=list(profiles(d))
        output={}
        for profile in todo:
            if time.monotonic()-start>240:
                break
            key=' '.join(f'{t}{s}' for s,t in profile)
            output[key]=check(profile,masks,red,counts,js,minimum,maximum)
        summary=Counter(r['reason'] for r in output.values())
        print(json.dumps(dict(n=25,maximum=maximum,degree=d,profile_total=len(todo),examined=len(output),
                              counts=summary)),flush=True)
        Path(f'root-{d}-max-{maximum}.json').write_text(json.dumps(output),encoding='utf-8')
        remaining+=len(todo)-len(output)+summary['open']
        examined+=len(output)
    print('::orx:: '+json.dumps(dict(phase='profiles',step=len(cases),of=len(cases),
          m={'profiles_examined':examined,'profiles_left':remaining})),flush=True)
