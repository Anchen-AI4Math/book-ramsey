"""Standalone stdlib-only integer checker for maximum-degree profile files.

Run python replay_profiles.py <directory> with the degree9,10,11-profiles.json
files in that directory. The accompanying proof explains the two aggregate rows.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def partitions(n, maximum):
    if n == 0:
        yield ()
    for a in range(min(n, maximum), 0, -1):
        for rest in partitions(n-a, a):
            yield (a,)+rest


def all_profiles(d):
    names = set()
    for partition in partitions(d,d):
        for kinds in product(*['PC' if a>=3 else 'P' for a in partition]):
            parts=sorted(zip(partition,kinds),key=lambda z:(z[0],z[1]=='C'))
            names.add(' '.join(f'{kind}{a}' for a,kind in parts))
    return names


def verify_one(d, profile, entry):
    t=24-d
    S=set(range(d))
    H=[set() for _ in S]
    descriptor=[]
    for part in profile.split():
        size=int(part[1:])
        first=len(descriptor)
        for pos in range(size):
            last=first+pos
            if pos:
                H[last].add(last-1)
                H[last-1].add(last)
            index=min(pos,size-1-pos) if part[0]=='P' else 0
            descriptor.append(f'{part}.{index}')
        if part[0]=='C':
            H[first].add(last)
            H[last].add(first)
    require(len(descriptor)==d,profile)

    # Independent direct color tally for every pair in the root neighborhood.
    spines=[]
    for u,v in combinations(range(d),2):
        red=v in H[u]
        used=sum((w in H[u])==red==(w in H[v]) for w in S-{u,v})
        room=(2-used-1) if red else (9-used)
        require(room>=0,f'unexpected precluded profile {profile}')
        lhs,rhs=sorted((descriptor[u],descriptor[v]))
        key=f'e{int(red)}-{lhs}-{rhs}-{room}'
        spines.append((u,v,red,room,key))

    weights=entry.get('weights',{})
    require(all(type(v) is int and v>0 for v in weights.values()),'invalid weights')
    seen_keys={key for _,_,_,_,key in spines} | {'d-'+s for s in descriptor}
    seen_keys.update(f'{prefix}@{a}' for a in range(t) for prefix in ('T','cross'))
    require(set(weights)<=seen_keys,'unknown row')
    # Precompute the local part of the weighted capacity; it does not depend
    # on the outside mask. Its charges are accumulated from actual triangles.
    budget=sum(weights.get('d-'+descriptor[u],0)*(d-1-len(H[u])) for u in S)
    budget+=sum(room*weights.get(key,0) for _,_,_,room,key in spines)
    agg=[(key.split('@')[0],int(key.split('@')[1]),w)
         for key,w in weights.items() if '@' in key]
    best=None
    seen=0
    for k in range(d+1):
        # j counts red neighbors of this outside vertex among the other t-1.
        jrange=range(max(0,t-10),min(t-1,d-k)+1)
        if not jrange:
            continue
        for chosen in combinations(S,k):
            R=set(chosen)
            B=S-R
            b=len(B)
            if any(len(B-{u}-H[u])>9 for u in B):
                continue
            charges=sum(weights.get('d-'+descriptor[u],0) for u in R)
            from_S=0
            for u,v,red,room,key in spines:
                if (u in R)==red==(v in R):
                    if not room:
                        break
                    charges+=weights.get(key,0)
                    from_S+=1
            else:
                seen+=1
                total=t*charges-budget
                for mode,a,w in agg:
                    tangent=2*a*b
                    constant=-2*d*comb(a+1,2)
                    # Use the least possible row for every legal j.
                    if mode=='cross':
                        per_mask=2*from_S+7*k+tangent+min((d-2*b)*j for j in jrange)
                        constant-=9*d*t
                    else:
                        per_mask=tangent+min((d-2*b+6)*j-3*j*(t-1-j) for j in jrange)
                        constant+=6*comb(t,3)-16*comb(t,2)
                    total+=w*(t*per_mask+constant)
                best=total if best is None else min(best,total)

    kind=entry['reason']
    if kind=='no_mask':
        require(seen==0,profile)
    elif kind=='weighted':
        require(seen==entry['patterns'] and best==entry['minimum'] and best>0,profile)
    elif kind=='open':
        require(seen==entry['patterns'] and not weights,profile)
    else:
        raise ValueError(f'unrecognized outcome {kind}')
    return seen,best


def unique_keys(pairs):
    result=dict(pairs)
    require(len(pairs)==len(result),'duplicate JSON keys')
    return result


def main(folder):
    total=0
    unresolved=0
    for d in (9,10,11):
        data=json.loads((folder/f'degree{d}-profiles.json').read_text(),object_pairs_hook=unique_keys)
        require(data.keys()==all_profiles(d),'incomplete or redundant profile list')
        count=Counter()
        masks=0
        margins=[]
        for name,entry in data.items():
            seen,margin=verify_one(d,name,entry)
            masks+=seen
            count[entry['reason']]+=1
            if entry['reason']=='weighted':
                margins.append(margin)
        total+=len(data)
        unresolved+=count['open']
        print(json.dumps(dict(degree=d,profiles=len(data),legal_masks=masks,
                              min_margin=min(margins),counts=count)),flush=True)
    return total,unresolved


if __name__=='__main__':
    main(Path(sys.argv[1]))
