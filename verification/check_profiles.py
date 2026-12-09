"""Exact audit of degree-12 exclusion at n=25, conditional on the degree-12 ceiling."""
from itertools import combinations,product
import json
from pathlib import Path

def partitions(n,least=1):
    if n==0: yield ()
    for s in range(least,n+1):
        for tail in partitions(n-s,s): yield (s,)+tail

def all_keys():
    keys=set()
    for lengths in partitions(12):
        for kinds in product(*( ("P","C") if s>=3 else ("P",) for s in lengths)):
            cs=sorted(zip(lengths,kinds),key=lambda p:(p[0],p[1]=="C"))
            keys.add(" ".join(f"{kind}{s}" for s,kind in cs))
    return keys

def check(key,entry):
    edges=set()
    labels=[]
    tri=0
    for name in key.split():
        start=len(labels)
        k,s=name[0],int(name[1:])
        edges.update((u,u+1) for u in range(start,start+s-1))
        if k=="C":
            edges.add((start,start+s-1))
            tri+=s==3
        labels.extend(f"{name}.{min(j,s-1-j) if k=='P' else 0}" for j in range(s))
    allv=set(range(12))
    nbr=[{w for w in allv if tuple(sorted((u,w))) in edges} for u in allv]
    if entry["reason"]=="hand":
        assert 7*len(edges)-90+3*sum(not x for x in nbr)+3*tri>0
        return
    terms=[]
    for i in range(12):
        terms.append((f"d-{labels[i]}",11-len(nbr[i]),1<<i,True))
    for u,v in combinations(range(12),2):
        red=(u,v) in edges
        pages=(nbr[u]&nbr[v]) if red else allv-{u,v}-nbr[u]-nbr[v]
        cap=(1 if red else 9)-len(pages)
        if cap<0:
            assert entry["reason"]=="internal"
            return
        a,b=sorted((labels[u],labels[v]))
        terms.append((f"e{int(red)}-{a}-{b}-{cap}",cap,(1<<u)|(1<<v),red))
    assert entry["reason"]=="weighted"
    weights=entry["weights"]
    assert set(weights)<={k for k,*_ in terms} and all(type(w) is int and w>0 for w in weights.values())
    weighted=[(weights[k],bits,c) for k,_,bits,c in terms if k in weights]
    budget=sum(weights.get(k,0)*cap for k,cap,*_ in terms)
    zero=[(bits,c) for _,cap,bits,c in terms if cap==0]
    anti=[sum(1<<w for w in allv-{u}-nbr[u]) for u in range(12)]
    low=None
    num=0
    for mask in range(4096):
        comp=4095^mask
        if mask.bit_count()>10: continue
        if any(comp>>u&1 and (comp&anti[u]).bit_count()>9 for u in range(12)): continue
        if any((mask if c else comp)&bits==bits for bits,c in zero): continue
        num+=1
        val=12*sum(w for w,bits,c in weighted if (mask if c else comp)&bits==bits)-budget
        low=val if low is None else min(val,low)
    assert num==entry["patterns"] and low==entry["minimum"] and low>0

def run():
    data=json.loads(Path("certificates/degree12-profiles.json").read_text())
    assert set(data)==all_keys() and len(data)==232
    for k,v in data.items(): check(k,v)
    print("Verified all 232 degree-12 neighborhoods and every attachment; maximum red degree <=11 at n=25.")

