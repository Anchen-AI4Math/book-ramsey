"""Finite-order book constraints, using probabilities of individual labeled graphs.

Column j is the probability of any one labeling in isomorphism class j for
six ordered vertices drawn uniformly without replacement. A valid graph gives
nonnegative columns, some positive. Every generated row has dot product <=0
with that vector. A nonnegative integer combination positive in every column
is therefore a checkable contradiction.
"""
from itertools import combinations_with_replacement, permutations
import json
import os
from pathlib import Path


def pairs(k):
    # Adding a vertex appends bits, leaving the previous graph in low bits.
    return [(a, b) for b in range(k) for a in range(b)]


def classes(k):
    edges = pairs(k)
    index = {edge: i for i, edge in enumerate(edges)}
    maps = [[1 << index[tuple(sorted((p[a], p[b])))] for a, b in edges]
            for p in permutations(range(k))]
    ids = [-1] * (1 << len(edges))
    representatives = []
    for h, label in enumerate(ids):
        if label >= 0:
            continue
        bits = [i for i in range(len(edges)) if h & (1 << i)]
        for mapping in maps:
            ids[sum(mapping[i] for i in bits)] = len(representatives)
        representatives.append(h)
    return ids, representatives


def bounds(k, graph, degree_limit=13):
    """Return (name, remaining capacity, incidence truth table for one new vertex)."""
    neighbors = [0] * k
    for i, (a, b) in enumerate(pairs(k)):
        if graph & (1 << i):
            neighbors[a] |= 1 << b
            neighbors[b] |= 1 << a
    full = (1 << k) - 1
    for v in range(k):
        yield f'd{v}', degree_limit - neighbors[v].bit_count(), [
            int(bool(col & (1 << v))) for col in range(1 << k)]
    for a, b in pairs(k):
        red = bool(neighbors[a] & (1 << b))
        mask = (1 << a) | (1 << b)
        if red:
            used = (neighbors[a] & neighbors[b]).bit_count()
        else:
            used = (full & ~(mask | neighbors[a] | neighbors[b])).bit_count()
        yield f'e{a}{b}', (2 if red else 9) - used, [
            int((col & mask) == (mask if red else 0)) for col in range(1 << k)]


def rows(n, catalog, degree_limit=13):
    import numpy as np

    ids, six = catalog[6]
    result = []
    names = []
    for k in (4, 5):
        m = n - k
        bits = k * (k-1) // 2
        for h in catalog[k][1]:
            options = [(extension, ids[h | (extension << bits)])
                       for extension in range(1 << (15-bits))]
            labels = [j for _, j in options]
            x = np.array([ext & ((1 << k)-1) for ext, _ in options])
            y = np.array([(ext >> k) & ((1 << k)-1) for ext, _ in options])
            constraints = [(name, cap, np.array(inc)) for name, cap, inc in bounds(k, h, degree_limit)]

            def record(key, coefficients):
                integers = np.zeros(len(six), dtype=np.int64)
                np.add.at(integers, labels, coefficients)
                names.append(f'{k}/{h}/{key}')
                result.append(integers)

            if k == 5:
                for name, cap, incidence in constraints:
                    record(name, m*incidence[x] - cap)
                continue

            # For a fixed embedding, every remaining capacity is nonnegative.
            # Expand products, counting ordered distinct new vertices separately
            # from the diagonal. The global dot product integrates over embeddings.
            for (a, c, i), (b, d, j) in combinations_with_replacement(constraints, 2):
                record(f'{a}*{b}', -c*d + m*(d*i[x] + c*j[x] - i[x]*j[x])
                       - m*(m-1)*i[x]*j[y])
            for name, cap, i in constraints:
                # For integral K = number of contributing external vertices,
                # (K-l)(K-l-1) >= 0 for every integer l.
                for l in range(cap):
                    record(f'{name}@{l}', -m*(m-1)*i[x]*i[y] + 2*l*m*i[x] - l*(l+1))
    return names, np.array(result)


def solve(n, catalog, degree_limit=13):
    import numpy as np
    import scipy
    from scipy.optimize import linprog

    names, mat = rows(n, catalog, degree_limit)
    nr, nc = mat.shape
    # Maximize the least column of a convex combination of rows.
    problem = np.column_stack((-mat.T, np.ones(nc)))
    objective = np.r_[np.zeros(nr), -1]
    norm = np.r_[np.ones(nr), 0].reshape(1, -1)
    solution = linprog(objective, A_ub=problem, b_ub=np.zeros(nc), A_eq=norm,
                       b_eq=[1], bounds=[(0, None)]*nr + [(None, None)],
                       method='highs', options={'threads': 1, 'time_limit': 100})
    print(json.dumps(dict(n=n, rows=nr, columns=nc, scipy=scipy.__version__,
                          status=solution.message)), flush=True)
    if not solution.success:
        raise RuntimeError(solution.message)
    print('optimal minimum column', float(solution.x[-1]))
    if solution.x[-1] <= 1e-9:
        # The LP multipliers give a candidate distribution for designing cuts.
        # Normalize with orbit sizes because q[h] is mass per labeling.
        from collections import Counter
        orbits = Counter(catalog[6][0])
        q = -solution.ineqlin.marginals
        q = q / sum(orbits[j]*v for j,v in enumerate(q))
        candidate = dict(n=n, largest_row=float(max(mat @ q)), min_entry=float(min(q)),
                         labeling_weights={str(h):float(w) for h,w in zip(catalog[6][1],q) if w})
        print('numerical relaxation', json.dumps(candidate), flush=True)
        Path(f'extension-relaxation-{n}.json').write_text(json.dumps(candidate), encoding='utf-8')
        return False
    weights = [max(0, round(float(w)*10**12)) for w in solution.x[:-1]]
    # Python integers throughout the decisive check, without overflow.
    sums = [sum(w*int(x) for w, x in zip(weights, col) if w) for col in mat.T]
    if min(sums) <= 0:
        return False
    certificate = dict(n=n, degree_limit=degree_limit, min_column=min(sums),
                       rows={name:w for name,w in zip(names,weights) if w})
    print('certificate', json.dumps(certificate), flush=True)
    Path(f'extension-certificate-{n}.json').write_text(json.dumps(certificate), encoding='utf-8')
    return True


def main():
    from theory.local_limits import limit_process
    limit_process()
    for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
        os.environ[name] = '1'
    catalog = {k:classes(k) for k in (4,5,6)}
    assert [len(catalog[k][1]) for k in (4,5,6)] == [11,34,156]
    # Ordered six-tuples in the feasible K11,11 give an integer control for
    # every matrix coefficient convention, including the repeated-vertex term.
    from math import perm
    labeled = {}
    for side in range(64):
        h = sum(1 << i for i,(a,b) in enumerate(pairs(6)) if (side >> a ^ side >> b) & 1)
        s = side.bit_count()
        labeled[h] = labeled.get(h,0) + perm(11,s)*perm(11,6-s)
    control = [labeled.get(h,0) for h in catalog[6][1]]
    _, matrix = rows(22, catalog)
    assert max(matrix @ control) <= 0
    proven = solve(25, catalog)
    print('::orx:: '+json.dumps(dict(phase='extensions', step=1, of=1,
                                     m={'order':25, 'certified':int(proven)})), flush=True)
