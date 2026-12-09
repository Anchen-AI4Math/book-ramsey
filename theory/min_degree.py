"""Six-vertex extension inequalities conditional on a distinguished minimum-degree vertex."""
from itertools import permutations,combinations_with_replacement
import json
import os
from pathlib import Path
import time

def rooted(k):
    edges=[(i,j) for j in range(1,k) for i in range(j)]
    def index(i,j): return max(i,j)*(max(i,j)-1)//2+min(i,j)
    maps=[]
    for tail in permutations(range(1,k)):
        p=(0,)+tail
        maps.append([1<<index(p[i],p[j]) for i,j in edges])
    ids=[-1]*(1<<len(edges)); reps=[]
    for h in range(len(ids)):
        if ids[h]>=0:continue
        bits=[i for i in range(len(edges)) if h>>i&1]
        for mapping in maps: ids[sum(mapping[i] for i in bits)]=len(reps)
        reps.append(h)
    return ids,reps

def nbrs(k,h):
    r=[0]*k
    for j in range(k):
        for i in range(j):
            if h>>(j*(j-1)//2+i)&1:
                r[i]|=1<<j;r[j]|=1<<i
    return r

def matrix(D,cat,maximum=11,lower=None):
    import numpy as np
    from scipy.sparse import csr_matrix
    ids,rep=cat[6]
    valid=[]
    for h in rep:
        r=nbrs(6,h)
        valid.append(r[0].bit_count()<=D and all((r[i]&r[j]).bit_count()<=2 for j in range(6) for i in range(j) if r[i]>>j&1))
    reindex=np.full(len(rep),-1)
    nc=sum(valid)
    reindex[valid]=np.arange(nc)
    labels=reindex[ids]
    data=[];indices=[];offsets=[0];names=[]
    for k in (4,5):
        m=25-k
        t=k*(k-1)//2
        for h in cat[k][1]:
            suffix=np.arange(1<<(15-t))
            idx=labels[h+(suffix<<t)]
            good=idx>=0
            idx,suffix=idx[good],suffix[good]
            if len(idx)==0:continue
            x=suffix% (1<<k);y=(suffix>>k)% (1<<k)
            root=nbrs(k,h)
            opts=[]
            def add(key,cap,feature):
                opts.append((key,cap,feature(x).astype(int),feature(y).astype(int)))
            for u,r in enumerate(root):
                add(f"d{u}",(D if u==0 else maximum)-r.bit_count(),lambda x:(x>>u)&1)
                floor=D if u==0 or lower is None else lower
                add(f"l{u}",24-floor-(k-1-r.bit_count()),lambda x:1-((x>>u)&1))
                for v in range(u):
                    edge=(r>>v)&1; mask=(1<<u)|(1<<v)
                    used=((r&root[v]).bit_count() if edge else k-2-(r|root[v]).bit_count())
                    add(f"e{v}{u}",(2 if edge else 9)-used,lambda x:(x&mask)==(mask if edge else 0))
            def row(key,values):
                coeff=np.bincount(idx,weights=values,minlength=nc).astype(int)
                nz=np.flatnonzero(coeff)
                if len(nz):
                    names.append(f"{k}/{h}/{key}")
                    indices.extend(nz.tolist());data.extend(coeff[nz].tolist());offsets.append(len(data))
            if k==5:
                for a,c,i,_ in opts: row(a,m*i-c)
            else:
                for (a,c,i,_),(b,d,j,j2) in combinations_with_replacement(opts,2):
                    row(a+"*"+b,-c*d+m*(d*i+c*j-i*j)-m*(m-1)*i*j2)
                for a,c,i,j in opts:
                    for l in range(min(c,m)):
                        row(f"{a}@{l}",-m*(m-1)*i*j+2*l*m*i-l*(l+1))
    return names,csr_matrix((data,indices,offsets),shape=(len(names),nc))

def run():
    from theory.local_limits import limit_process
    limit_process()
    for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[key]="1"
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import hstack
    cat={k:rooted(k) for k in (4,5,6)}
    directory=Path("rooted-cases");directory.mkdir(exist_ok=True)
    for D in (10,9,8,7,6,5,4,3):
        output=directory/f"{D}.json"
        if output.exists():continue
        start=time.monotonic()
        names,A=matrix(D,cat)
        scale=np.maximum(abs(A).max(axis=1).toarray().flatten(),1)
        B=A.multiply((1.0/scale)[:,None]).tocsr()
        n=B.shape[1]
        active=np.arange(0,B.shape[0],29)
        cert=None; reason="round limit"
        for step in range(80):
            if time.monotonic()-start>50:reason="time limit";break
            C=hstack((B[active],-np.ones((len(active),1))),format="csr")
            sol=linprog(np.r_[np.zeros(n),1.],A_ub=C,b_ub=np.zeros(len(active)),A_eq=[np.r_[np.ones(n),0]],b_eq=[1],
                        bounds=[(0,None)]*n+[(None,None)],method="highs-ipm",options={"threads":1,"time_limit":12})
            if not sol.success:reason=sol.message;break
            if sol.fun>1e-10:
                w=np.rint(-sol.ineqlin.marginals/scale[active]*10**14).astype(np.int64)
                # Weights and final sums use unbounded Python integers.
                sums=[0]*n; rows={}
                for idx,wi in zip(active,w):
                    if wi<=0:continue
                    wi=int(wi); rows[names[idx]]=wi
                    for z in range(A.indptr[idx],A.indptr[idx+1]):
                        sums[A.indices[z]]+=wi*int(A.data[z])
                if min(sums)>0:
                    cert=dict(n=25,min_degree=D,max_degree=11,rows=rows,min_column=min(sums));reason="integer certificate";break
            viol=B@sol.x[:-1]-sol.fun
            order=np.flatnonzero(viol>1e-8)
            if not len(order):reason="no separation";break
            active=np.union1d(active,order[np.argsort(viol[order])[-96:]])
        row=dict(d=D,rows=A.shape[0],columns=n,reason=reason,seconds=time.monotonic()-start)
        if cert:row["certificate"]=cert
        output.write_text(json.dumps(row))
        print(json.dumps({k:v for k,v in row.items() if k!="certificate"}),flush=True)

