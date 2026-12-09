"""Complete the x=7 branch by exact enumeration of the 7+18 vertex cut."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations
import json
from pathlib import Path
from time import monotonic

LOW = range(7)
HIGH = range(18)
PAIRS = list(combinations(LOW,2))
TRIPLES = [sum(1<<i for i in triple) for triple in combinations(LOW,3)]


def low_graphs():
    # Zero is the unique internal-degree-four vertex; its neighbors are 1..4.
    seen=set()
    for edges in combinations(combinations(range(1,7),2),7):
        rows=[0]*7
        for i,j in list(edges)+[(0,k) for k in range(1,5)]:
            rows[i]|=1<<j
            rows[j]|=1<<i
        if any(r.bit_count()!=3 for r in rows[1:]) or tuple(rows) in seen:
            continue
        if any((rows[i]&rows[j]).bit_count()>2 for i,j in PAIRS):
            continue
        for a in permutations(range(1,5)):
            for b in permutations((5,6)):
                p=(0,)+a+b
                seen.add(tuple(sum(((rows[i]>>j)&1)<<k for k,j in enumerate(p)) for i in p))
        yield rows


def incidences(rows):
    # All low pairs have codegree two. Each exterior column has size one,
    # two or three, with multiplicities 4,12,2 respectively.
    room={(i,j):2-(rows[i]&rows[j]).bit_count() for i,j in PAIRS}
    for tri in combinations_with_replacement(TRIPLES,2):
        columns=list(tri)
        used=[sum((m>>i)&1 for m in tri) for i in LOW]
        for (i,j),capacity in room.items():
            pair=(1<<i)|(1<<j)
            n=capacity-sum(m&pair==pair for m in tri)
            if n<0:
                break
            columns.extend([pair]*n)
            used[i]+=n
            used[j]+=n
        else:
            for i in LOW:
                n=8-rows[i].bit_count()-used[i]
                if n<0:
                    break
                columns.extend([1<<i]*n)
            else:
                assert Counter(m.bit_count() for m in columns)=={1:4,2:12,3:2}
                yield sorted(columns)


def subset_sums(keys):
    values=[0]
    for k in keys:
        values.extend([v+k for v in values])
    return values


def exterior_domains(rows,columns):
    # Six saturated low rows give exact codegrees, and the seventh gives an
    # upper bound. Each base-16 digit counts neighbors of one low vertex.
    # The extra high digit counts total neighbors in the exterior.
    keys=[(1<<24)+sum(((col>>i)&1)<<(4*(i-1)) for i in range(1,7)) for col in columns]
    first=subset_sums(keys[:9])
    last=defaultdict(list)
    for right,val in enumerate(subset_sums(keys[9:])):
        last[val].append(right<<9)
    exceptional=sum((c&1)<<h for h,c in enumerate(columns))
    domains=[]
    for h,col in enumerate(columns):
        required=[3-((col>>i)&1)-(rows[i]&col).bit_count() for i in LOW]
        if min(required)<0:
            return []
        goal=((9-col.bit_count())<<24)+sum(required[i]<<(4*(i-1)) for i in range(1,7))
        possibilities=[]
        for left,val in enumerate(first):
            for right in last.get(goal-val,()):
                mask=left|right
                if not (mask&(1<<h)) and (mask&exceptional).bit_count()<=required[0]:
                    possibilities.append(mask)
        if not possibilities:
            return []
        domains.append(possibilities)
    return domains


def compatible(h,mask,k,other,columns):
    red=(mask>>k)&1
    return red==((other>>h)&1) and (
        (mask&other).bit_count()+(columns[h]&columns[k]).bit_count() <= (2 if red else 4))


def search(domains,columns,deadline,stats):
    vertices=range(len(domains))
    if monotonic()>=deadline:
        raise TimeoutError
    stats['nodes']+=1
    # A singleton fixes the entire incident exterior row. Enforce all
    # two-vertex conditions against that row before branching again.
    checked=set()
    while True:
        h=next((i for i in vertices if len(domains[i])==1 and i not in checked),None)
        if h is None:
            break
        checked.add(h)
        row=domains[h][0]
        for i in vertices:
            if i==h:
                continue
            domains[i]=[m for m in domains[i] if compatible(h,row,i,m,columns)]
            if not domains[i]:
                return None
    if len(checked)==len(domains):
        return [ds[0] for ds in domains]
    h=min((i for i in vertices if len(domains[i])>1),key=lambda i:len(domains[i]))
    for row in domains[h]:
        child=domains.copy()
        child[h]=[row]
        answer=search(child,columns,deadline,stats)
        if answer is not None:
            return answer
    return None


def main():
    from theory.local_limits import limit_process
    from verifier import evaluate
    limit_process(cpu_index=-2)
    deadline=monotonic()+240
    stats=Counter()
    finished=False
    witness=False
    try:
        for rows in low_graphs():
            stats['low_graphs']+=1
            for columns in incidences(rows):
                if monotonic()>=deadline:
                    raise TimeoutError
                stats['incidences']+=1
                domains=exterior_domains(rows,columns)
                if not domains:
                    stats['empty_domain']+=1
                    continue
                stats['searched']+=1
                completion=search(domains,columns,deadline,stats)
                if completion is not None:
                    edges=[(i,j) for i,j in PAIRS if rows[i]&(1<<j)]
                    edges.extend((i,h+7) for h,col in enumerate(columns) for i in LOW if col&(1<<i))
                    edges.extend((h+7,k+7) for h,k in combinations(HIGH,2) if completion[h]&(1<<k))
                    graph=dict(n=25,red_edges=edges)
                    print('candidate verification',evaluate(graph),flush=True)
                    assert evaluate(graph)['violated_spines']==0
                    Path('witness25.json').write_text(json.dumps(graph))
                    witness=True
                    break
            if witness:
                break
        finished=not witness
    except TimeoutError:
        print('time limit reached',flush=True)
    print(json.dumps(dict(d=9,x=7,exhausted=finished,witness=witness,**stats)),flush=True)
    print('::orx:: '+json.dumps(dict(phase='completion',step=1,of=1,
          m={'exhausted':int(finished),'witness':int(witness),'incidences':stats['incidences']})),flush=True)
