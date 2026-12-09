"""The 111-edge triangle class with one triply attached exterior vertex, case 6."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb, prod
import os
from pathlib import Path
import tempfile
import time

from .cycle_census import checksum
from .cycle_tree import ALL, HAS, ROWS, at_most, bits
from .cyclic import triangle_score, write_json
from .local_driver import RESERVE, free_bytes, restrict


FREE = (1<<15)-1
FULL = (1<<25)-1
Z = range(6)
PAIRS = tuple(combinations(Z,2))
BOUNDS = tuple(min((u-v)%6,(v-u)%6) for u,v in PAIRS)
CATALOGUES = {
    4: (5,5,5,1,6,0,0,0), 5: (6,4,5,1,5,1,0,0),
    6: (6,5,5,0,5,0,0,1), 7: (7,4,4,1,4,1,1,0)}


def word(vertices):
    return sum(1<<v for v in vertices)


def opening_counts():
    results = {}
    for case, counts in CATALOGUES.items():
        residual = [sum(sum(counts[m] for m in range(8) if m>>i&1 and m>>j&1)
                        for j in range(3) if j!=i) for i in range(3)]
        by_type = {}
        for pivot,multiplicity in enumerate(counts):
            if not multiplicity:
                continue
            groups = [n-int(m==pivot) for m,n in enumerate(counts)]
            caps = [3-(pivot>>i&1)-(pivot & (7^(1<<i))).bit_count() for i in range(3)]
            patterns = labelled = 0
            for number in product(*(range(n+1) for n in groups)):
                if sum(number)!=9-pivot.bit_count():
                    continue
                observed = [sum(number[m] for m in range(8) if m>>i&1) for i in range(3)]
                if any(v>cap or v<cap-residual[i] or
                       (residual[i]<2 and not pivot>>i&1 and v!=cap)
                       for i,(v,cap) in enumerate(zip(observed,caps))):
                    continue
                patterns+=1
                labelled+=prod(comb(n,k) for n,k in zip(groups,number))
            by_type[pivot]={"labelled":labelled,"patterns":patterns}
        results[case]=by_type
    if [min(item["labelled"] for item in results[c].values()) for c in (4,5,6,7)]!=[810,1806,1,3515]:
        raise ValueError("Opening row census disagrees")
    return results


def six_degrees(groups):
    return tuple(sum(m>>i&1 for m in groups) for i in Z)


def incidence_groups():
    masks2=[word(p) for p in PAIRS]
    need=defaultdict(list)
    for doubles in combinations_with_replacement(masks2,3):
        need[six_degrees(doubles)].append(doubles)
    masks3=[word(p) for p in combinations(Z,3)]
    pair_masks=[word(p) for p in PAIRS]
    groups=[]
    for triples in combinations_with_replacement(masks3,2):
        remaining=tuple(2-n for n in six_degrees(triples))
        for doubles in need.get(remaining,()):
            design=tuple(sorted((*doubles,*triples)))
            signature=tuple(sum(g&m==m for g in design) for m in pair_masks)
            if all(a<=b for a,b in zip(signature,BOUNDS)):
                groups.append((design,sum(x<<(4*k) for k,x in enumerate(signature))))
    groups.sort()
    if len({g for g,_ in groups})!=len(groups):
        raise ValueError("A group design was generated twice")
    return groups


def catalogue(out):
    items=incidence_groups()
    designs=[g for g,_ in items]
    signatures=[s for _,s in items]
    lookup=defaultdict(list)
    for i,s in enumerate(signatures):
        lookup[s].append(i)
    ids={g:i for i,g in enumerate(designs)}
    moves=[]
    for rotation in Z:
        for sign in (1,-1):
            image=[word((rotation+sign*v)%6 for v in Z if m>>v&1) for m in range(64)]
            moves.append([ids[tuple(sorted(image[g] for g in group))] for group in designs])
    target=sum(x<<(4*k) for k,x in enumerate(BOUNDS))
    raw=canonical=weights=0
    with out.open("xb") as stream:
        for i,first in enumerate(signatures):
            if i%64==0 and free_bytes()<RESERVE:
                raise RuntimeError("System memory reserve reached while counting the incidences")
            left=target-first
            for j in range(i,len(items)):
                for k in lookup.get(left-signatures[j],()):
                    if k<j:
                        continue
                    raw+=1
                    key=(i,j,k)
                    images={tuple(sorted((p[i],p[j],p[k]))) for p in moves}
                    if key!=min(images):
                        continue
                    canonical+=1
                    weights+=len(images)
                    stream.write(bytes([len(images),*designs[i],*designs[j],*designs[k]]))
    if raw!=weights:
        raise ValueError("Group triples fail the orbit-weight identity")
    return {"single_groups":len(items),"distinct_signatures":len(lookup),"unordered_group_triples":raw,
            "orbits":canonical,"sum_orbit_weights":weights,"sha256":checksum(out)}


def fixed_graph(groups):
    """Free points 0..14, low triangle 15..17, fourth clique point 18, six-cycle 19..24."""
    adj=[0]*25
    def red(i,j):
        adj[i]|=1<<j
        adj[j]|=1<<i
    for i,j in combinations(range(15,19),2):
        red(i,j)
    for z in Z:
        red(18,19+z)
        red(19+z,19+(z+1)%6)
    for x,g in enumerate(groups):
        red(x,15+x//5)
        for z in bits(g):
            red(x,19+z)
    return adj


def base_domains(known):
    domains=[(HAS[15] if (known[x].bit_count()==4) else ALL^HAS[15]) & (ALL^HAS[x])
             for x in range(15)]
    for f in range(15,25):
        deg=8 if f<18 else 9
        if known[f].bit_count()!=deg:
            raise ValueError("Incorrect degree at fixed point")
        slack=0
        for y in range(25):
            if y==f:
                continue
            red=(known[f]>>y)&1
            dy=8 if 15<=y<18 else 9
            upper=2 if red else deg+dy-14
            slack+=upper-red*(dy-1)
            if y>=15:
                deficit=upper-(known[f]&known[y]).bit_count()
                if deficit<0:
                    raise ValueError("Invalid fixed-pair page count")
                slack-=deficit
        if slack<0:
            raise ValueError("Negative fixed-vertex slack")
        outside=known[f]&FREE
        for x in range(15):
            upper=(2 if known[f]>>x&1 else deg-5)-(known[x]&known[f]).bit_count()
            domains[x]&=at_most(outside,upper)
            domains[x]&=ALL ^ at_most(outside,upper-slack-1)
    return domains


def compatible_domain(known, domains, remaining, pivot, value):
    real=ROWS[value]&FREE
    next_rows=list(domains)
    for j in bits(remaining):
        red=bool(real & (1<<j))
        next_rows[j]&=HAS[pivot] if red else ALL^HAS[pivot]
        cap=(2 if red else 4)-(known[pivot]&known[j]).bit_count()
        next_rows[j]&=at_most(real,cap)
    return next_rows


def search(known, base, node_limit, deadline):
    trace=bytearray()
    assignment={}
    def visit(remaining, domains):
        if not remaining:
            return dict(assignment)
        if len(trace)>=node_limit or (len(trace)%512==0 and
                                     (time.monotonic()>deadline or free_bytes()<RESERVE)):
            raise OverflowError
        v=min(bits(remaining),key=lambda j:domains[j].bit_count())
        trace.append(v)
        rest=remaining^(1<<v)
        for value in bits(domains[v]):
            assignment[v]=ROWS[value]&FREE
            witness=visit(rest,compatible_domain(known,domains,rest,v,value))
            if witness is not None:
                return witness
        return None
    try:
        answer=visit(FREE,base)
    except OverflowError:
        return "unknown",b"",None
    return ("SAT",b"",answer) if answer is not None else ("excluded",bytes(trace),None)


def direct_row(known, x):
    """Independent proof check using actual red and blue fixed-vertex neighborhoods."""
    # Rows contain an extra bookkeeping bit at index 15 if five real neighbors are needed.
    domain=(HAS[15] if known[x].bit_count()==4 else ALL^HAS[15]) & (ALL^HAS[x])
    for f in range(15,25):
        neighbors=known[f]
        upper=[]
        fixed_deficit=0
        for y in range(25):
            if y==f:
                continue
            red=bool(neighbors & (1<<y))
            dy=8 if 15<=y<18 else 9
            bound=2 if red else neighbors.bit_count()+dy-14
            upper.append(bound)
            if y>=15:
                fixed_deficit+=bound-(known[y]&neighbors).bit_count()
        real_total=sum((8 if 15<=z<18 else 9)-1 for z in bits(neighbors))
        slack=sum(upper)-real_total-fixed_deficit
        red=bool(known[x] & (1<<f))
        if red:
            cap=2-(known[x]&neighbors).bit_count()
        else:
            blue_fixed=(FULL^FREE) & ~((1<<f)|known[x]|neighbors)
            # x is blue to f. On the other 14 free vertices count the union
            # of the exterior red neighbors of f and the selected red row of x.
            blue_constant=14-(neighbors&FREE).bit_count()-(9-known[x].bit_count())
            cap=9-blue_fixed.bit_count()-blue_constant
        col=neighbors&FREE
        domain &= at_most(col,cap)
        domain &= ALL ^ at_most(col,cap-slack-1)
    return domain


def check_tree(known, certificate):
    pos=0
    starting={}
    assigned=[]
    def replay(remaining):
        nonlocal pos
        if not remaining or pos>=len(certificate):
            raise ValueError("Missing row branch")
        x=certificate[pos]
        pos+=1
        if x>=15 or not remaining & (1<<x):
            raise ValueError("Invalid or repeated pivot")
        if x not in starting:
            starting[x]=direct_row(known,x)
        possible=starting[x]
        for y,row in assigned:
            red=bool(row & (1<<x))
            possible &= HAS[y] if red else ALL^HAS[y]
            if red:
                cap=2-(known[x]&known[y]).bit_count()
            else:
                blue_fixed=((FULL^FREE)&~(known[x]|known[y])).bit_count()
                blue_constant=13-(9-known[x].bit_count())-(9-known[y].bit_count())
                cap=9-blue_fixed-blue_constant
            possible &= at_most(row,cap)
        for k in bits(possible):
            assigned.append((x,ROWS[k]&FREE))
            replay(remaining^(1<<x))
            assigned.pop()
    replay(FREE)
    if pos!=len(certificate):
        raise ValueError("Unconsumed row certificate suffix")
    return pos


def graph_check(known, solution):
    from verifier import evaluate
    adj=known[:]
    for v,row in solution.items():
        adj[v]|=row
    if any(bool(adj[x] & (1<<y))!=bool(adj[y] & (1<<x)) for x,y in combinations(range(25),2)):
        raise ValueError("Asymmetric completion")
    g={"n":25,"red_edges":[(x,y) for x,y in combinations(range(25),2) if adj[x]>>y&1]}
    if len(g["red_edges"])!=111 or evaluate(g,3,10)["violated_spines"] or triangle_score(g,3,10)!=(0,0):
        raise ValueError("A decoded 111-edge candidate fails the independent book checks")
    return g


def explore(out, seconds=140, node_limit=10000):
    out.mkdir(parents=True,exist_ok=False)
    write_json(out/"opening-domains.json",opening_counts())
    print('::orx:: {"phase":"incidence","step":0,"of":1}',flush=True)
    incidence=catalogue(out/"incidences.bin")
    write_json(out/"incidence.json",incidence)
    print("Saturated six-cycle incidences",json.dumps(incidence),flush=True)
    print('::orx:: {"phase":"incidence","step":1,"of":1}',flush=True)
    total=incidence["orbits"]
    print("::orx:: "+json.dumps({"phase":"outer","step":0,"of":max(1,total)}),flush=True)
    deadline=time.monotonic()+seconds
    counts=Counter()
    nodes=0
    largest=0
    with (out/"incidences.bin").open("rb") as designs, (out/"trees.bin").open("xb") as trees, (out/"cases.tsv").open("x") as records:
        for i in range(total):
            if time.monotonic()>deadline or (i%32==0 and free_bytes()<RESERVE):
                break
            data=designs.read(16)
            if len(data)!=16:
                raise ValueError("Incomplete incidence file")
            known=fixed_graph(data[1:])
            state,proof,solution=search(known,base_domains(known),node_limit,deadline)
            counts[state]+=1
            if state=="excluded":
                n=check_tree(known,proof)
                nodes+=n
                largest=max(n,largest)
            offset=trees.tell()
            trees.write(proof)
            print(i,state,len(proof),offset,file=records)
            if solution is not None:
                write_json(out/"witness.json",graph_check(known,solution))
                break
    processed=sum(counts.values())
    result={"case":6,"orbits":total,"excluded":counts["excluded"],"replayed":counts["excluded"],
            "witnesses":counts["SAT"],"processed":processed,"unresolved":total-counts["excluded"]-counts["SAT"],
            "active_cutoffs":counts["unknown"],"tree_nodes":nodes,"max_tree_nodes":largest,
            "tree_sha256":checksum(out/"trees.bin"),"all_excluded":counts["excluded"]==total}
    write_json(out/"summary.json",result)
    print("111 triangle class 6",json.dumps(result),flush=True)
    print("::orx:: "+json.dumps({"phase":"outer","step":processed if total else 1,"of":max(1,total),
                                "m":{k:result[k] for k in ("orbits","excluded","replayed","unresolved","witnesses","tree_nodes")}}),flush=True)
    return result


def run():
    out=Path.home()/".local/share/openresearch/files/book-ramsey/three-low-triangle-six"/os.environ["ORX_RUN_ID"]
    explore(out)


def audit(out):
    with tempfile.TemporaryDirectory() as tmp:
        rebuilt=catalogue(Path(tmp)/"designs.bin")
    if rebuilt!=json.loads((out/"incidence.json").read_bytes()) or rebuilt["sha256"]!=checksum(out/"incidences.bin"):
        raise ValueError("Incidence directory failed regeneration")
    num=nodes=0
    with (out/"incidences.bin").open("rb") as ds, (out/"trees.bin").open("rb") as proofs, (out/"cases.tsv").open() as records:
        for idx,line in enumerate(records):
            i,status,n,offset=line.split()
            data=ds.read(16)
            if int(i)!=idx or int(offset)!=proofs.tell() or len(data)!=16:
                raise ValueError("Invalid case numbering or certificate offset")
            if status=="excluded":
                amount=int(n)
                payload=proofs.read(amount)
                if len(payload)!=amount:
                    raise ValueError("Truncated proof")
                nodes+=check_tree(fixed_graph(data[1:]),payload)
                num+=1
            elif status not in ("unknown","SAT") or int(n)!=0:
                raise ValueError("Incorrect nonterminal record")
        if proofs.read(1):
            raise ValueError("Trailing proof data")
    saved=json.loads((out/"summary.json").read_bytes())
    if (num,nodes)!=(saved["excluded"],saved["tree_nodes"]):
        raise ValueError("Summary disagrees with replay")
    return {"incidence_orbits":rebuilt["orbits"],"replayed":num,"nodes":nodes}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    action=parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--out",type=Path)
    action.add_argument("--audit",type=Path)
    args=parser.parse_args()
    print(restrict(memory_mib=160,minimum_mib=80),flush=True)
    if args.audit:
        print(audit(args.audit))
    else:
        explore(args.out.resolve())
