"""Outer approximation to finite-population flag moment positivity at order 25."""
import json
import os
from pathlib import Path
from theory.extension_lp import classes,rows

def run():
    from theory.local_limits import limit_process
    limit_process()
    for var in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS"):
        os.environ[var]="1"
    import numpy as np
    from scipy.optimize import linprog
    cat={k:classes(k) for k in (4,5,6)}
    names,base=rows(25,cat)
    coeff=list(base)
    known=set(names)
    ids=np.asarray(cat[6][0])
    roots=cat[4][1]
    # Distinct labelled completions on x,y plus their mutual edge.
    suffix=np.arange(512)
    x=suffix%16
    y=(suffix//16)%16
    bins={h:ids[h+64*suffix] for h in roots}
    trace=[]
    for it in range(80):
        mat=np.asarray(coeff)
        scale=np.maximum(np.abs(mat).max(axis=1),1)
        scaled=mat/scale[:,None]
        nc=mat.shape[1]
        ans=linprog(np.r_[np.zeros(nc),1.],A_ub=np.column_stack((scaled,-np.ones(len(coeff)))),
                    b_ub=np.zeros(len(coeff)),A_eq=[np.r_[np.ones(nc),0]],b_eq=[1],
                    bounds=[(0,None)]*nc+[(None,None)],method="highs",
                    options={"threads":1,"time_limit":50})
        if not ans.success:
            print(ans.message,flush=True)
            break
        gap=ans.x[-1]
        if gap>1e-10:
            weights=[max(0,round(float(v)*10**17)) for v in -ans.ineqlin.marginals/scale]
            active=[i for i,w in enumerate(weights) if w]
            sums=[sum(weights[i]*int(mat[i,j]) for i in active) for j in range(nc)]
            if min(sums)>0:
                cert=dict(n=25,min_column=min(sums),rows={names[i]:weights[i] for i in active})
                Path("order25.json").write_text(json.dumps(cert))
                print("CERTIFIED",it,len(active),min(sums),flush=True)
                return
        new=0
        for h in roots:
            p=ans.x[:-1][bins[h]]
            pair=np.bincount(16*x+y,weights=p,minlength=256).reshape(16,16)
            M=21*np.diag(pair.sum(axis=1))+210*(pair+pair.T)
            eig,vec=np.linalg.eigh(M)
            for k in np.where(eig < -1e-9)[0]:
                z=np.rint(64*vec[:,k]/np.abs(vec[:,k]).max()).astype(int)
                key=f"4/{h}/sq_"+",".join(map(str,z))
                if key in known: continue
                vals=-21*z[x]*z[x]-420*z[x]*z[y]
                row=np.zeros(nc,dtype=np.int64)
                np.add.at(row,bins[h],vals)
                if row@ans.x[:-1]<=0: continue
                names.append(key)
                known.add(key)
                coeff.append(row)
                new+=1
        trace.append(dict(iteration=it,margin=gap,new=new))
        print(json.dumps(trace[-1]),flush=True)
        if not new: break
    Path("moment-trace.json").write_text(json.dumps(trace))

