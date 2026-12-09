"""Root neighborhood is fixed; enforce its exact induced pattern frequencies."""
import json
from itertools import permutations
from math import perm
from pathlib import Path
import time
import os
from theory.min_degree import matrix,rooted,nbrs

def counts(profile):
    edges=set();d=0
    for token in profile.split():
        size=int(token[1:])
        for j in range(size-1): edges.add((d+j,d+j+1))
        if token[0]=="C": edges.add((d,d+size-1))
        d+=size
    out={}
    for k in range(2,6):
        for sample in permutations(range(d),k):
            code=sum((tuple(sorted((sample[i],sample[j]))) in edges)<<(j*(j-1)//2+i)
                     for j in range(1,k) for i in range(j))
            key=(k,code);out[key]=out.get(key,0)+1
    return out

def run():
    from theory.local_limits import limit_process
    limit_process()
    for v in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):os.environ[v]="1"
    import numpy as np
    from scipy.sparse import csr_matrix,hstack,vstack
    from scipy.optimize import linprog
    cat={k:rooted(k) for k in (4,5,6)}
    ids,rep=cat[6]
    valid=[]
    for h in rep:
        r=nbrs(6,h)
        valid.append(all((r[i]&r[j]).bit_count()<=2 for j in range(6) for i in range(j) if r[i]>>j&1))
    cols=np.full(len(rep),-1)
    cols[valid]=np.arange(sum(valid))
    labels=cols[ids]
    mult=np.bincount(labels[labels>=0])
    patterns={}
    for h,c in enumerate(labels):
        if c<0:continue
        r=nbrs(6,h)
        for k in range(2,6):
            if any(not (r[0]>>j&1) for j in range(1,k+1)): break
            code=sum(((r[i+1]>>(j+1))&1)<<(j*(j-1)//2+i) for j in range(1,k) for i in range(j))
            key=(k,code)
            if key not in patterns:patterns[key]=np.zeros(len(mult),dtype=np.int64)
            patterns[key][c]+=1
    cp=Path("frequency-cases");cp.mkdir(exist_ok=True)
    profiles=json.loads(Path("certificates/surviving-profiles.json").read_text())
    for D in (10,9):
        base_names,base=matrix(D,cat,maximum=D,lower=7)
        for rec in profiles:
            if rec["max_red_degree"]!=D:continue
            profile=rec["profile"]
            file=cp/(profile.replace(" ","-")+".json")
            if file.exists(): continue
            start=time.monotonic()
            freq=counts(profile)
            # Zero frequency forbids every column where the labelled pattern occurs.
            allowed=np.ones(len(mult),dtype=bool)
            extra=[];names=list(base_names)
            for (k,h),col in patterns.items():
                number=freq.get((k,h),0)
                if not number:
                    allowed &= col==0
                else:
                    eq=perm(24,k)*col-number*mult
                    extra.extend((eq,-eq))
                    names.extend((f"freq+/{k}/{h}",f"freq-/{k}/{h}"))
            A=vstack((base,csr_matrix(np.array(extra))),format="csr")[:,allowed]
            scale=np.maximum(abs(A).max(axis=1).toarray().ravel(),1)
            B=A.multiply((1/scale)[:,None]).tocsr()
            n=A.shape[1]
            active=np.r_[np.arange(0,base.shape[0],41),np.arange(base.shape[0],A.shape[0])]
            reason="round or time limit"; cert=None
            for step in range(50):
                if time.monotonic()-start>24:break
                C=hstack((B[active],-np.ones((len(active),1))),format="csr")
                sol=linprog(np.r_[np.zeros(n),1.],A_ub=C,b_ub=np.zeros(len(active)),A_eq=[np.r_[np.ones(n),0]],
                            b_eq=[1],bounds=[(0,None)]*n+[(None,None)],method="highs-ipm",
                            options={"threads":1,"time_limit":8})
                if not sol.success:reason=sol.message;break
                if sol.fun>1e-10:
                    w=np.rint(-sol.ineqlin.marginals/scale[active]*1e16).astype(np.int64)
                    sums=[0]*n;rows={}
                    for idx,wi in zip(active,w):
                        if wi<=0:continue
                        wi=int(wi);rows[names[idx]]=wi
                        for z in range(A.indptr[idx],A.indptr[idx+1]):
                            sums[A.indices[z]]+=wi*int(A.data[z])
                    if min(sums)>0:
                        cert=dict(n=25,root_max=D,profile=profile,min_column=min(sums),rows=rows)
                        reason="integer certificate";break
                viol=B@sol.x[:-1]-sol.fun
                bad=np.flatnonzero(viol>1e-8)
                if not len(bad):reason="no separation";break
                active=np.union1d(active,bad[np.argsort(viol[bad])[-160:]])
            row=dict(profile=profile,d=D,columns=n,reason=reason,seconds=time.monotonic()-start)
            print(json.dumps(row),flush=True)
            if cert:row["certificate"]=cert
            part=file.with_suffix(".tmp");part.write_text(json.dumps(row));part.replace(file)

