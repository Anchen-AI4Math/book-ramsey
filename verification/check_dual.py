"""Verify book (3,10) extension duals using only Python integer arithmetic.
Bit (j choose 2)+i denotes edge i,j for i<j. See results/proof.md for validity.
"""
import json
from collections import defaultdict
from itertools import permutations
from math import perm
from pathlib import Path
import sys


def edge(h,i,j):
    i,j=sorted((i,j))
    return h>>(j*(j-1)//2+i)&1


def ordered_budget(h,k,name,n,minimum=None,maximum=None):
    m=n-k
    def term(tag):
        idx=[int(c) for c in tag[1:]]
        if tag.startswith(("d","l")):
            i,=idx
            if tag.startswith("l"):
                assert minimum is not None
                match=lambda v: 1-edge(h,i,v)
                cap=n-1-(maximum if maximum is not None and i==0 else minimum)
            else:
                match=lambda v: edge(h,i,v)
                cap=maximum if maximum is not None else (13 if minimum is None else (minimum if i==0 else 11))
        elif tag.startswith("e"):
            i,j=idx
            colour=edge(h,i,j)
            match=lambda v: int(edge(h,i,v)==colour==edge(h,j,v))
            cap=2 if colour else 9
        else: raise ValueError(tag)
        left=cap-sum(match(v) for v in range(k) if v not in idx)
        return left,match(k),match(k+1) if k==4 else 0
    if name.startswith("sq_"):
        z=list(map(int,name[3:].split(",")))
        assert k==4 and len(z)==16
        def val(v): return z[sum(edge(h,i,v)<<i for i in range(k))]
        x,y=val(4),val(5)
        return -m*x*x-m*(m-1)*x*y
    if "*" in name:
        a,b=name.split("*")
        c,x,_=term(a)
        d,y,y2=term(b)
        # Negative product of the two remaining budgets, with distinct outside draws.
        return -(c-m*x)*d + m*(c-x)*y-m*(m-1)*x*y2
    if "@" in name:
        a,l=name.split("@")
        l=int(l)
        _,x,y=term(a)
        return -m*(m-1)*x*y + 2*l*m*x-l*(l+1)
    assert k==5
    c,x,_=term(name)
    return m*x-c


def pattern(h,vertices):
    code=0
    for j,v in enumerate(vertices):
        for i,u in enumerate(vertices[:j]):
            code+=edge(h,u,v)<<(j*(j-1)//2+i)
    return code


def audit(path):
    if not __debug__: raise RuntimeError("Run with Python assertions enabled")
    record=json.loads(Path(path).read_text())
    certificate=record.get("certificate",record)
    n=certificate["n"]
    assert n>=25
    minimum=certificate.get("min_degree")
    maximum=certificate.get("root_max")
    frequencies=defaultdict(int)
    if maximum is not None:
        assert n==25 and maximum in (9,10)
        minimum=7
        edges=set()
        offset=0
        for token in certificate["profile"].split():
            size=int(token[1:])
            assert size>=1 and (token[0]=="P" or (token[0]=="C" and size>=3))
            edges.update((i,i+1) for i in range(offset,offset+size-1))
            if token[0]=="C":edges.add((offset,offset+size-1))
            offset+=size
        assert offset==maximum
        host=sum(1<<(v*(v-1)//2+u) for u,v in edges)
        for k in range(2,6):
            for v in permutations(range(offset),k): frequencies[k,pattern(host,v)]+=1
    elif minimum is not None:
        assert n==25 and certificate["max_degree"]==11 and 3<=minimum<=10
    by_root=defaultdict(list)
    freq_terms=defaultdict(int)
    constant=0
    for key,w in certificate["rows"].items():
        k,h,op=key.split("/")
        assert type(w) is int and w>0
        if k in ("freq+","freq-"):
            assert maximum is not None and 2<=int(h)<=5
            size,mask=int(h),int(op)
            factor=w if k=="freq+" else -w
            freq_terms[size,mask]+=factor*perm(24,size)
            constant-=factor*frequencies[size,mask]
            continue
        k,h=int(k),int(h)
        assert k in (4,5) and type(w) is int and w>0
        by_root[k,h].append((op,w))
    totals=[]
    remaining=set(range(1<<15))
    while remaining:
        first=next(iter(remaining))
        neighbors=[v for v in range(1,6) if edge(first,0,v)]
        admissible=minimum is None or (
            (len(neighbors)<=minimum if maximum is None else
             (len(neighbors)<2 or frequencies[len(neighbors),pattern(first,neighbors)]>0)) and
            all(sum(edge(first,i,v)*edge(first,j,v) for v in range(6) if v not in (i,j))<=2
                for j in range(1,6) for i in range(j) if edge(first,i,j)))
        stack=[first]
        remaining.remove(first)
        total=0
        while stack:
            h=stack.pop()
            if admissible:
                total+=constant
                if maximum is not None:
                    for size in range(2,6):
                        if any(not edge(h,0,v) for v in range(1,size+1)):break
                        total+=freq_terms.get((size,pattern(h,list(range(1,size+1)))),0)
                for k in (4,5):
                    root=h% (1<<(k*(k-1)//2))
                    total+=sum(w*ordered_budget(h,k,op,n,minimum,maximum) for op,w in by_root[k,root])
            for t in range(int(minimum is not None),5):
                # Adjacent transpositions generate all six-vertex relabellings.
                v=list(range(6))
                v[t],v[t+1]=v[t+1],v[t]
                new=sum(edge(h,v[i],v[j])<<(j*(j-1)//2+i) for j in range(1,6) for i in range(j))
                if new in remaining:
                    remaining.remove(new)
                    stack.append(new)
        if admissible: totals.append(total)
    assert (minimum is not None or len(totals)==156) and min(totals)>0
    assert min(totals)==certificate["min_column"]
    print(json.dumps(dict(n=n,min_degree=minimum,rows=len(certificate["rows"]),labelled=2**15,
                          classes=len(totals),min_column=min(totals))))

if __name__=="__main__":
    for path in sys.argv[1:]: audit(path)
