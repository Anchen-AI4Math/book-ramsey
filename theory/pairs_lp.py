"""Invariant inequalities on an unordered pair of distinct outside vertices."""
from pathlib import Path
from itertools import combinations
import json,os,time
from theory.anchor import structure

def matrix(key):
    import numpy as np
    from scipy.sparse import coo_matrix
    h,gens=structure(key);d=len(h);t=24-d;full=(1<<d)-1
    def mapmask(m,g):return sum(1<<g.get(i,i) for i in range(d) if m>>i&1)
    perm=[[mapmask(m,g) for m in range(1<<d)] for g in gens]
    def partition(size,move):
        rep=[-1]*size
        for q in range(size):
            if rep[q]>=0:continue
            queue=[q];rep[q]=q
            while queue:
                v=queue.pop()
                for i in range(len(gens)):
                    z=move(v,i)
                    if rep[z]<0:rep[z]=q;queue.append(z)
        return np.array(rep)
    maskrep=partition(1<<d,lambda v,i:perm[i][v])
    rooted=partition(d*(1<<d),lambda v,i:d*perm[i][v//d]+gens[i].get(v%d,v%d))
    pop=np.array([i.bit_count() for i in range(1<<d)])
    raw=np.arange(1<<d)
    lo=np.maximum(t-10,7-pop);hi=np.minimum(t-1,d-pop)
    good=lo<=hi
    cap=[]
    for i,row in enumerate(h):
        red=raw>>i&1
        c=np.where(red,2-pop[raw&row],9-pop[(full^raw)&(full^(row|(1<<i)))])
        good &= c>=0;cap.append(c)
    spine=[]
    for u,v in combinations(range(d),2):
        bits=(1<<u)|(1<<v); red=(h[u]>>v)&1
        b=(1-pop[h[u]&h[v]] if red else 9-pop[full^(h[u]|h[v]|bits)])
        charge=((raw if red else full^raw)&bits)==bits
        if b==0:good &= ~charge
        assert b>=0
        spine.append((f"edge:{maskrep[bits]}",b,charge.astype(int)))
    masks=raw[good]
    a=[];b=[];col=[]
    for m in masks:
        if maskrep[m]!=m:continue
        p=masks[maskrep[masks]>=m]
        for c in (0,1):
            feasible=(pop[m&p]+np.maximum(0,lo[m]+lo[p]-t)<=2 if c else
                      1+pop[full^(m|p)]+np.maximum(0,t-2-hi[m]-hi[p])<=9)
            pp=p[feasible]
            a.extend([m]*len(pp));b.extend(pp);col.extend([c]*len(pp))
    a=np.asarray(a);b=np.asarray(b);c=np.asarray(col);n=len(c);js=np.arange(n,dtype=np.int32)
    names=[];rowids={};rr=[];cc=[];vv=[]
    def idx(name):
        if name not in rowids:rowids[name]=len(names);names.append(name)
        return rowids[name]
    def add(row,v):
        nz=np.flatnonzero(v).astype(np.int32)
        rr.append(np.full(len(nz),idx(row),np.int32) if isinstance(row,str) else row[nz].astype(np.int32))
        cc.append(nz);vv.append(v[nz].astype(np.int32))
    for u in range(d):
        group=maskrep[1<<u]
        seen=(a>>u&1)+(b>>u&1)
        add(f"degree+:{group}",t*seen-2*(d-1-pop[h[u]]))
        add(f"degree-:{group}",2*(7-1-pop[h[u]])-t*seen)
    for name,budget,charge in spine:add(name,t*(charge[a]+charge[b])-2*budget)
    def index_lookup(prefix,labels):
        return np.array([idx(f"{prefix}:{v}") for v in labels])
    for src,dst in ((a,b),(b,a)):
        for u in range(d):
            # Root--outside adjacency is blue; root contributes no page to S--outside edges.
            rrids=index_lookup("cross",rooted[u::d])
            page=((src>>u&1)==c)&((dst>>u&1)==c)
            add(rrids[src],(t-1)*page-cap[u][src])
        add(index_lookup("upperJ",maskrep)[src],(t-1)*c-hi[src])
        add(index_lookup("lowerJ",maskrep)[src],lo[src]-(t-1)*c)
    residual=np.where(c,2-pop[a&b],8-pop[full^(a|b)])
    for mid in range(t):
        left=np.clip(mid,lo[a],hi[a]);right=np.clip(mid,lo[b],hi[b])
        upper=(2*(t-1)-2*(left+right))*(t-1)*c+left**2+right**2
        add(f"goodman:{mid}",2*(t-1)*(t-2)-3*upper-2*(t-1)*residual)
    M=coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(len(names),n)).tocsr()
    M.eliminate_zeros()
    return names,M

def run():
    from theory.local_limits import limit_process
    limit_process()
    for k in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):os.environ[k]="1"
    import numpy as np
    from scipy.sparse import hstack
    from scipy.optimize import linprog
    cp=Path("pair-cases");cp.mkdir(exist_ok=True)
    cases=json.loads(Path("certificates/surviving-profiles.json").read_text())
    for rec in sorted(cases,key=lambda a:(len(a["profile"].split()),a["profile"])):
        key=rec["profile"];file=cp/(key.replace(" ","-")+".json")
        if file.exists():continue
        start=time.monotonic();names,M=matrix(key);nr,n=M.shape
        active=np.unique(np.linspace(0,n-1,min(n,24),dtype=int))
        reason="round or time limit";cert=None
        for it in range(100):
            if time.monotonic()-start>25:break
            A=hstack((M[:,active],-np.ones((nr,1))),format="csr")
            res=linprog(np.r_[np.zeros(len(active)),1.],A_ub=A,b_ub=np.zeros(nr),
                        A_eq=[np.r_[np.ones(len(active)),0]],b_eq=[1],
                        bounds=[(0,None)]*len(active)+[(None,None)],method="highs",
                        options={"threads":1,"time_limit":8})
            if not res.success:reason=res.message;break
            if res.fun<=1e-8:reason="no separation";break
            w=np.rint(-res.ineqlin.marginals*10**10).astype(np.int64)
            scores=M.T@w
            if scores.min()>0:
                cert=dict(weights={s:int(v) for s,v in zip(names,w) if v},min_column=int(scores.min()))
                reason="integer certificate";break
            bad=np.flatnonzero(scores<=0)
            active=np.union1d(active,bad[np.argsort(scores[bad])[:36]])
        row=dict(profile=key,rows=nr,columns=n,reason=reason,seconds=time.monotonic()-start)
        print(json.dumps(row),flush=True)
        if cert:row["certificate"]=cert
        part=file.with_suffix(".tmp");part.write_text(json.dumps(row));part.replace(file)

