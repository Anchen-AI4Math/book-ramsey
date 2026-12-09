"""Verify book (3,10) extension duals using only Python integer arithmetic.
Bit (j choose 2)+i denotes edge i,j for i<j. See results/proof.md for validity.
"""
import json
from collections import defaultdict
from pathlib import Path
import sys


def edge(h,i,j):
    i,j=sorted((i,j))
    return h>>(j*(j-1)//2+i)&1


def ordered_budget(h,k,name,n):
    m=n-k
    def term(tag):
        idx=[int(c) for c in tag[1:]]
        if tag.startswith("d"):
            i,=idx
            match=lambda v: edge(h,i,v)
            cap=13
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


def audit(path):
    certificate=json.loads(Path(path).read_text())
    n=certificate["n"]
    assert n>=25
    by_root=defaultdict(list)
    for key,w in certificate["rows"].items():
        k,h,op=key.split("/")
        k,h=int(k),int(h)
        assert k in (4,5) and type(w) is int and w>0
        by_root[k,h].append((op,w))
    totals=[]
    remaining=set(range(1<<15))
    while remaining:
        first=next(iter(remaining))
        stack=[first]
        remaining.remove(first)
        total=0
        while stack:
            h=stack.pop()
            for k in (4,5):
                root=h% (1<<(k*(k-1)//2))
                total+=sum(w*ordered_budget(h,k,op,n) for op,w in by_root[k,root])
            for t in range(5):
                # Adjacent transpositions generate all six-vertex relabellings.
                v=list(range(6))
                v[t],v[t+1]=v[t+1],v[t]
                new=sum(edge(h,v[i],v[j])<<(j*(j-1)//2+i) for j in range(1,6) for i in range(j))
                if new in remaining:
                    remaining.remove(new)
                    stack.append(new)
        totals.append(total)
    assert len(totals)==156 and min(totals)>0
    assert min(totals)==certificate["min_column"]
    print(json.dumps(dict(n=n,rows=len(certificate["rows"]),labelled=2**15,
                          classes=len(totals),min_column=min(totals))))

if __name__=="__main__":
    for path in sys.argv[1:]: audit(path)

