"""Couple all possible root degrees by permutation invariance and neighborhood counts."""
import json
import os
from pathlib import Path
from itertools import permutations,combinations
from collections import Counter,defaultdict
from math import perm
import time

def build(D):
    import numpy as np
    from scipy.sparse import block_diag,csr_matrix,hstack,vstack
    from theory.min_degree import rooted,nbrs,matrix
    from theory.extension_lp import classes
    cat={k:rooted(k) for k in (4,5,6)}
    ids,reps=cat[6]
    all6,unrep=classes(6)
    def possible(h):
        r=nbrs(6,h)
        return all((r[i]&r[j]).bit_count()<=2 for i,j in combinations(range(6),2) if r[i]>>j&1)
    keep=[i for i,h in enumerate(reps) if possible(h)]
    ix={old:i for i,old in enumerate(keep)}
    n=len(ix); labels=[ix.get(x,-1) for x in ids]
    mult=np.bincount([x for x in labels if x>=0])
    small={k:classes(k) for k in (2,3,4,5)}
    def key(k,h):return small[k][0][h]
    def encode(v,r):
        return sum(((r[v[i]]>>v[j])&1)<<(j*(j-1)//2+i) for j in range(len(v)) for i in range(j))
    # Counts in one orbit, summed over every labelling of a given small pattern class.
    pat=defaultdict(lambda:np.zeros(n,dtype=int))
    for h,c in enumerate(labels):
        if c<0:continue
        r=nbrs(6,h)
        for k in range(2,6):
            if not r[0]>>k&1 or not r[0]>>1&1:break
            pat[k,key(k,encode(list(range(1,k+1)),r))][c]+=1
    def families(d):
        if d==D:
            return [case["profile"] for case in json.loads(Path("certificates/surviving-profiles.json").read_text()) if case["max_red_degree"]==D]
        items=[(s,t) for s in range(1,d+1) for t in ("P","C") if t=="P" or s>=3]
        def parts(rem,start,chosen):
            if rem==0:yield " ".join(chosen)
            for i in range(start,len(items)):
                s,t=items[i]
                if s>rem:break
                yield from parts(rem-s,i,chosen+[f"{t}{s}"])
        return list(parts(d,0,[]))
    def census(profile):
        r=[]
        for token in profile.split():
            a=len(r);size=int(token[1:]);r.extend([0]*size)
            for j in range(size-1+(token[0]=="C")):
                u,v=a+j,a+(j+1)%size;r[u]|=1<<v;r[v]|=1<<u
        out=Counter()
        # Every unordered subset has k! labellings of the same unlabelled class.
        from math import factorial
        for k in range(2,6):
            for v in combinations(range(len(r)),k):out[k,key(k,encode(v,r))]+=factorial(k)
        return out
    degrees=list(range(7,D+1));mats=[];rn=[];profiles=[];pc=[]
    for d in degrees:
        names,A=matrix(d,cat,maximum=D,lower=7)
        mats.append(A);rn+= [f"{d}:{x}" for x in names]
        for H in families(d):profiles.append((d,H));pc.append(census(H))
    B=block_diag(mats,format="csr")
    B=hstack((B,csr_matrix((B.shape[0],len(profiles)),dtype=int)),format="csr")
    m=B.shape[1];off=n*len(degrees)
    eq=[];en=[]
    def equality(name,arr):en.append(name);eq.append(csr_matrix(arr.reshape(1,-1)))
    groups=defaultdict(list)
    for i,old in enumerate(keep):groups[all6[reps[old]]].append(i)
    for g,cs in groups.items():
        for c in cs[1:]:
            a=np.zeros(m,dtype=int)
            for i in range(len(degrees)):a[i*n+c]=1;a[i*n+cs[0]]=-1
            equality(f"exchange:{g}:{c}",a)
    for i,d in enumerate(degrees):
        a=np.zeros(m,dtype=int);a[i*n:(i+1)*n]=mult
        a[off:]=[-int(j==d) for j,H in profiles]
        equality(f"mass:{d}",a)
        for (k,q),col in pat.items():
            a=np.zeros(m,dtype=int);a[i*n:(i+1)*n]=perm(24,k)*col
            a[off:]=[-p[k,q] if g==d else 0 for (g,H),p in zip(profiles,pc)]
            equality(f"freq:{d}:{k}:{q}",a)
    # The global maximum degree is attained by at least one vertex.
    a=np.zeros(m,dtype=int);a[off:]=[1-25*int(d==D) for d,H in profiles]
    B=vstack((B,csr_matrix(a.reshape(1,-1))),format="csr");rn.append("attained")
    return B,rn,vstack(eq,format="csr"),en

def run():
    from theory.local_limits import limit_process
    limit_process()
    for v in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):os.environ[v]="1"
    import numpy as np
    from scipy.sparse import vstack,hstack,csr_matrix
    from scipy.optimize import linprog
    cp=Path("global-cases");cp.mkdir(exist_ok=True)
    for D in (9,10):
        path=cp/f"{D}.json"
        if path.exists():continue
        start=time.monotonic()
        B,rn,E,en=build(D)
        def scale(M):
            a=np.maximum(abs(M).max(axis=1).toarray().ravel(),1)
            return M.multiply((1/a)[:,None]).tocsr(),a
        S,bs=scale(B);F,es=scale(E)
        m=S.shape[1]
        eq=vstack((hstack((F,csr_matrix((F.shape[0],1)))),np.r_[np.ones(m),0][None,:]),format="csr")
        active=np.unique(np.r_[np.arange(0,B.shape[0],67),B.shape[0]-1])
        reason="time or round limit";cert=None
        for it in range(50):
            if time.monotonic()-start>140:break
            C=hstack((S[active],-np.ones((len(active),1))),format="csr")
            sol=linprog(np.r_[np.zeros(m),1.],A_ub=C,b_ub=np.zeros(len(active)),A_eq=eq,
                 b_eq=np.r_[np.zeros(F.shape[0]),1],bounds=[(0,None)]*m+[(None,None)],method="highs-ipm",
                 options={"threads":1,"time_limit":50})
            if not sol.success:reason=sol.message;break
            print(D,it,len(active),sol.fun,flush=True)
            if sol.fun>1e-11:
                sums=[0]*m;wts={}
                for M,names,ai,coeff in [(B,rn,active,-sol.ineqlin.marginals/bs[active]),
                                         (E,en,range(E.shape[0]),-sol.eqlin.marginals[:-1]/es)]:
                    for idx,v in zip(ai,coeff):
                        w=round(float(v)*10**24)
                        if not w:continue
                        if M is B:assert w>0
                        wts[names[idx]]=w
                        for z in range(M.indptr[idx],M.indptr[idx+1]):
                            sums[M.indices[z]]+=w*int(M.data[z])
                if min(sums)>0:
                    cert=dict(max_degree=D,min_column=min(sums),rows=wts)
                    reason="integer certificate";break
            viol=S@sol.x[:-1]-sol.fun
            bad=np.flatnonzero(viol>1e-8)
            if not len(bad):reason="no separation";break
            active=np.union1d(active,bad[np.argsort(viol[bad])[-256:]])
        row=dict(max_degree=D,reason=reason,seconds=time.monotonic()-start,columns=m)
        print(json.dumps(row),flush=True)
        if cert:row["certificate"]=cert
        path.write_text(json.dumps(row))

