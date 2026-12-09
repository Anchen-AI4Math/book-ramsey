"""Fix S=N(root) and z maximizing |N(z) intersect S|. Local finite LP separation."""
import json
from itertools import combinations
from math import comb
from pathlib import Path
import os,time

def structure(key):
    row=[];groups={};gens=[]
    for token in key.split():
        s=int(token[1:]);p=len(row);row.extend([0]*s)
        groups.setdefault(token,[]).append(p)
        for j in range(s-1+(token[0]=="C")):
            i,v=p+j,p+(j+1)%s
            row[i]|=1<<v;row[v]|=1<<i
        gens.append({p+i:p+s-1-i for i in range(s)})
        if token[0]=="C":gens.append({p+i:p+(i+1)%s for i in range(s)})
    for token,seq in groups.items():
        for a,b in zip(seq,seq[1:]):
            g={}
            for i in range(int(token[1:])):g[a+i]=b+i;g[b+i]=a+i
            gens.append(g)
    return row,gens

def anchors(h,gens):
    d=len(h);t=24-d;remain=set(range(1<<d));reps=[]
    while remain:
        x=min(remain);remain.remove(x);stack=[x]
        while stack:
            y=stack.pop()
            for g in gens:
                z=sum(1<<g.get(i,i) for i in range(d) if y>>i&1)
                if z in remain:remain.remove(z);stack.append(z)
        # Every outside vertex has at least t-10 red neighbors in T.
        if x.bit_count()<=d-(t-10):reps.append(x)
    return reps

def check(h,x):
    import numpy as np
    from scipy.optimize import linprog
    d=len(h);k=d+2;t=25-k
    # R consists of S, the root and the chosen outside vertex.
    row=[mask|(1<<d)|(((x>>u)&1)<<(d+1)) for u,mask in enumerate(h)]+[(1<<d)-1,x]
    deg=[r.bit_count() for r in row]
    if max(deg)>d:return {"why":"degree"}
    bits=np.arange(1<<k)
    bits=bits[((bits>>d)&1)==0]
    pop=np.array([i.bit_count() for i in range(1<<k)])
    bits=bits[pop[bits&((1<<d)-1)]<=x.bit_count()]
    z=[((bits>>i)&1).astype(int) for i in range(k)]
    rows=[];names=[];caps=[]
    def add(key,arr,cap):
        names.append(key);rows.append(arr);caps.append(cap)
    ok=np.ones(len(bits),dtype=bool);A=np.zeros(len(bits),dtype=int)
    for i in range(k):
        add(f"+d{i}",z[i],d-deg[i]);add(f"-d{i}",-z[i],deg[i]-7)
        for j in range(i):
            red=row[i]>>j&1
            inside=(row[i]&row[j]).bit_count() if red else k-2-(row[i]|row[j]).bit_count()
            cap=(2 if red else 9)-inside
            if cap<0:return {"why":"spine"}
            c=z[i]*z[j] if red else (1-z[i])*(1-z[j])
            add(f"e{i}-{j}",c,cap)
            A+=c
            if cap==0:ok &= c==0
    r=pop[bits]
    jj=[];indices=[]
    for j in range(t):
        active=ok & (r+j>=7) & (r+j<=d)
        for i in range(k):
            cr=pop[row[i]&bits]
            cb=k-1-pop[row[i]|bits] # only used for a blue spine
            active &= np.where(z[i]==1,cr+np.maximum(0,j+max(0,7-deg[i])-t)<=2,
                               cb+np.maximum(0,t-1-j-(d-deg[i]))<=9)
        ix=np.flatnonzero(active)
        indices.extend(ix);jj.extend([j]*len(ix))
    if not indices:return {"why":"empty"}
    ix=np.array(indices);j=np.array(jj);r=r[ix]
    arr=[v[ix] for v in rows]
    def second(key,v,cap):names.append(key);arr.append(v);caps.append(cap)
    for l in range(t):
        tangent=2*l*(k-r)
        intercept=k*l*(l+1)
        second(f"U{l}",tangent+(2*r-k)*j-3*j*(t-1-j)+7*j,
               18*comb(t,2)-6*comb(t,3)+intercept)
        second(f"X{l}",2*A[ix]+tangent+(2*r-k)*j+7*r,9*k*t+intercept)
    costs=(t*np.array(arr)-np.array(caps)[:,None]).T
    # Constant nonpositive rows can be discarded. Work only with strict integer witnesses.
    active=[0]
    for iteration in range(110):
        C=costs[active];nr=C.shape[1]
        sol=linprog(np.r_[np.zeros(nr),-1],A_ub=np.column_stack((-C,np.ones(len(C)))),
                    b_ub=np.zeros(len(C)),A_eq=[np.r_[np.ones(nr),0]],b_eq=[1],
                    bounds=[(0,None)]*nr+[(None,None)],method="highs",options={"threads":1,"time_limit":2})
        if not sol.success or sol.x[-1]<=1e-9:break
        w=np.rint(sol.x[:-1]*10**8).astype(np.int64)
        v=costs@w;wht={a:int(b) for a,b in zip(names,w) if b}
        if v.min()>0:return {"why":"weighted","weights":wht,"margin":int(v.min())}
        bad=np.argsort(v)[:4]
        new=[int(i) for i in bad if v[i]<=0 and i not in active]
        if not new:break
        active.extend(new)
    return {"why":"open"}

def run():
    from theory.local_limits import limit_process
    limit_process()
    for v in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):os.environ[v]="1"
    cp=Path("anchored-cases");cp.mkdir(exist_ok=True)
    for profile in json.loads(Path("certificates/surviving-profiles.json").read_text()):
        key=profile["profile"];h,gens=structure(key);cases=anchors(h,gens)
        directory=cp/key.replace(" ","-");directory.mkdir(exist_ok=True)
        opened=[]
        for x in cases:
            file=directory/f"{x}.json"
            if not file.exists():
                outcome=check(h,x)
                part=file.with_suffix(".tmp");part.write_text(json.dumps(outcome));part.replace(file)
            if json.loads(file.read_text())["why"]=="open": opened.append(x)
            # This first pass tests whether the whole profile closes. Resume individual
            # cases from saved masks when studying survivors.
            if opened: break
        print(json.dumps(dict(profile=key,possible_anchors=len(cases),checked=len(list(directory.glob("*.json"))),open_example=opened)),flush=True)

