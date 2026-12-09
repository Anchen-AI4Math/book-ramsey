"""Seven-vertex version of the exact finite-extension test, restricted to
columns having no red edge with three common red neighbours on the seven vertices.
Every seven-set of a feasible graph satisfies this induced-subgraph restriction.
"""
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from math import perm
import os
from pathlib import Path
from time import monotonic
from theory.extension_lp import bounds, classes, pairs


def allowed(h):
    nbr = [0]*7
    for i,(a,b) in enumerate(pairs(7)):
        if h & (1<<i):
            nbr[a] |= 1<<b
            nbr[b] |= 1<<a
    return all(not (nbr[a] >> b & 1) or (nbr[a] & nbr[b]).bit_count() < 3
               for a,b in pairs(7))


def build(n, catalog):
    import numpy as np
    from scipy.sparse import csr_matrix

    ids, all_graphs = catalog[7]
    kept = [j for j,h in enumerate(all_graphs) if allowed(h)]
    graphs = [all_graphs[j] for j in kept]
    mask = np.full(len(all_graphs), -1)
    mask[kept] = np.arange(len(kept))
    values, indices, offsets, names, seen = [], [], [0], [], set()
    for k in (6,5):
        m = n-k
        bits = k*(k-1)//2
        for h in catalog[k][1]:
            exts = np.arange(1 << (21-bits))
            col = mask[[ids[h | (int(ext)<<bits)] for ext in exts]]
            exts, col = exts[col >= 0], col[col >= 0]
            if not len(exts):
                continue
            x, y = exts % (1<<k), (exts >> k) % (1<<k)
            tests = [(name,c,np.array(f)) for name,c,f in bounds(k,h,12)]

            def record(key, coeff):
                row = np.zeros(len(kept), dtype=np.int32)
                np.add.at(row, col, coeff)
                if row.max() <= 0:
                    return
                digest = sha256(row.tobytes()).digest()
                if digest in seen:
                    return
                seen.add(digest)
                js = np.flatnonzero(row).astype(np.int32)
                indices.append(js)
                values.append(row[js])
                offsets.append(offsets[-1] + len(js))
                names.append(f'{k}/{h}/{key}')

            if k == 6:
                for a,c,f in tests:
                    record(a, m*f[x]-c)
            else:
                for (a,c,i),(b,d,j) in combinations_with_replacement(tests,2):
                    record(f'{a}*{b}', -c*d + m*(d*i[x]+c*j[x]-i[x]*j[x])
                           - m*(m-1)*i[x]*j[y])
                for a,c,i in tests:
                    for l in range(c):
                        record(f'{a}@{l}', -m*(m-1)*i[x]*i[y] + 2*l*m*i[x]-l*(l+1))
    matrix = csr_matrix((np.concatenate(values), np.concatenate(indices), offsets),
                        shape=(len(names), len(graphs)))
    return names, graphs, matrix


def solve(catalog):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import hstack
    names, graphs, a = build(25, catalog)
    nr, nc = a.shape
    print('LP shape', nr, nc, 'nnz', a.nnz, flush=True)
    scale = np.asarray(abs(a).max(axis=1).toarray()).ravel().astype(float)
    scaled = a.multiply((1/scale)[:,None]).tocsr()
    # Each q is proportional to the probability of one specific labeling.
    # A positive minimax optimum separates every nonnegative q of unit sum.
    # Begin with linear root constraints. On later rounds retain all active rows
    # and add the largest violations from the full, exact sparse matrix.
    active = np.array([s.startswith('6/') for s in names], dtype=bool)
    stop = monotonic() + 240
    while True:
        remaining = stop - monotonic()
        if remaining < 1:
            return -1
        num = int(sum(active))
        opt = linprog(np.r_[np.zeros(nc), 1],
                      A_ub=hstack([scaled[active], -np.ones((num,1))], format='csr'),
                      b_ub=np.zeros(num), A_eq=[np.r_[np.ones(nc),0]], b_eq=[1],
                      bounds=[(0,None)]*nc+[(None,None)],method='highs-ipm',
                      options={'threads':1,'time_limit':remaining})
        print('active',num,'solver',opt.status,opt.message,'iterations',opt.nit,flush=True)
        if not opt.success:
            return -1
        print('separation', opt.fun, flush=True)
        if opt.fun > 1e-10:
            break
        q = opt.x[:-1]
        residual = scaled @ q
        print('largest scaled row', max(residual), 'min entry', min(q), flush=True)
        violated = np.flatnonzero((~active) & (residual > 1e-9))
        if not len(violated):
            Path('seven-relaxation-25.json').write_text(json.dumps(
                {str(h):float(v) for h,v in zip(graphs,q) if v}), encoding='utf-8')
            return 0
        active[violated[np.argsort(residual[violated])[-128:]]] = True
    w = [0]*nr
    for r,x in zip(np.flatnonzero(active), -opt.ineqlin.marginals):
        w[r] = max(0, round(1e18*x/scale[r]))
    totals = [0]*nc
    for r,weight in enumerate(w):
        if weight:
            for idx in range(a.indptr[r],a.indptr[r+1]):
                totals[a.indices[idx]] += weight*int(a.data[idx])
    print('minimum integer column', min(totals), flush=True)
    if min(totals) <= 0:
        return 0
    cert = dict(n=25, k=7, degree_limit=12, min_column=min(totals),
                rows={key:v for key,v in zip(names,w) if v})
    Path('seven-certificate-25.json').write_text(json.dumps(cert), encoding='utf-8')
    return 1


def main():
    from theory.local_limits import limit_process
    limit_process()
    for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
        os.environ[key]='1'
    from theory.extension_lp import solve as solve_six
    catalog = {k:classes(k) for k in (4,5,6)}
    if solve_six(25, catalog, degree_limit=12):
        print('::orx:: '+json.dumps(dict(phase='extensions',step=1,of=1,
              m={'order':25,'certified':1,'solver_finished':1,'proof_vertices':6})),flush=True)
        return
    catalog[7] = classes(7)
    assert len(catalog[7][1]) == 1044
    _, graphs, control_matrix = build(22,catalog)
    weight = {}
    for s in range(128):
        h = sum(1<<i for i,(a,b) in enumerate(pairs(7)) if (s>>a ^ s>>b)&1)
        count = s.bit_count()
        weight[h] = weight.get(h,0) + perm(11,count)*perm(11,7-count)
    assert max(control_matrix @ [weight.get(h,0) for h in graphs]) <= 0
    del control_matrix
    result = solve(catalog)
    print('::orx:: '+json.dumps(dict(phase='extensions',step=1,of=1,
          m={'order':25,'certified':int(result==1),'solver_finished':int(result>=0)})),flush=True)
