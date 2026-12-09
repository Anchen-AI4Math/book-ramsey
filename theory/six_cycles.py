"""Exact SAT for the triangle with three disjoint six-cycles at order 25."""
from itertools import combinations, permutations, product
from pathlib import Path
import json
import os
import shutil
import subprocess
import time

from exact.general import lex_ge
from exact.local_driver import RESERVE, free_bytes, restrict
from exact.page_cnf import Formula
from theory.five_sat import bound, digest, interval, solve_formula


LOW = range(3)
GROUPS = [tuple(range(3 + 6*i, 9 + 6*i)) for i in LOW]
Z = range(21, 25)
HIGH = range(3, 25)
DIHEDRAL = [tuple((offset + sign*i) % 6 for i in range(6))
            for offset in range(6) for sign in (1, -1)]


def patterns():
    """Partition every allowed six-tuple under D6 on slots and S4 on bits."""
    masks = [m for m in range(16) if m.bit_count() == 2]
    labelled = {p for p in product(masks, repeat=6)
                if all(p[i] != p[i-1] for i in range(6))
                and all(sum(m >> z & 1 for m in p) == 3 for z in range(4))}
    names = [{m:sum(1 << perm[z] for z in range(4) if m >> z & 1)
              for m in masks} for perm in permutations(range(4))]
    remaining = labelled.copy()
    classes = []
    while remaining:
        seed = min(remaining)
        orbit = {tuple(rename[seed[i]] for i in order)
                 for order in DIHEDRAL for rename in names}
        assert orbit <= remaining
        remaining.difference_update(orbit)
        orientations = sorted({min(tuple(p[i] for i in order) for order in DIHEDRAL)
                               for p in orbit})
        classes.append((seed, len(orbit), orientations))
    assert sum(count for _,count,_ in classes) == len(labelled)
    return classes


def instance(classes, first):
    # Vertices 0..2 low, 3..20 in cyclic order in three groups, 21..24 empty.
    all_edges = list(combinations(range(25), 2))
    fixed = {}
    for u,v in all_edges:
        if u < 3:
            fixed[u,v] = v < 3 or v in GROUPS[u]
        elif u in Z:
            fixed[u,v] = False
        elif v < 21 and (u-3)//6 == (v-3)//6:
            fixed[u,v] = v-u in (1,5)
        elif u in GROUPS[0] and v in Z:
            fixed[u,v] = bool(classes[first][0][u-3] >> (v-21) & 1)
    unknown = [e for e in all_edges if e not in fixed]
    f = Formula(len(unknown))
    ids = {e:i for i,e in enumerate(unknown,1)}
    def edge(a,b):
        return ids[min(a,b),max(a,b)]

    # First group is chosen with smallest orbit index. Orient each of the other
    # two cycles by its dihedral action with the four Z labels now fixed.
    for group in GROUPS[1:]:
        choices = []
        for _,_,orientations in classes[first:]:
            for p in orientations:
                selector = f.variable()
                choices.append(selector)
                for i,u in enumerate(group):
                    for j,z in enumerate(Z):
                        e = edge(u,z)
                        f.clause(-selector, e if p[i] >> j & 1 else -e)
        f.clause(*choices)
    lex_ge(f,[(edge(v,z),edge(w,z)) for v,w in zip(GROUPS[1],GROUPS[2]) for z in Z])
    for a,b in combinations(GROUPS,2):
        for left,right in ((a,b),(b,a)):
            for u in left:
                interval(f,[edge(u,v) for v in right],2,2)

    for u,v in combinations(HIGH,2):
        common = []
        used = 0
        for w in range(25):
            if w in (u,v):
                continue
            e1 = (min(u,w),max(u,w))
            e2 = (min(v,w),max(v,w))
            if fixed.get(e1) is False or fixed.get(e2) is False:
                continue
            if e1 in fixed and e2 in fixed:
                used += 1
            elif e1 in fixed or e2 in fixed:
                common.append(ids[e2] if e1 in fixed else ids[e1])
            else:
                term = f.variable()
                f.clause(-ids[e1],-ids[e2],term)
                common.append(term)
        # Equal degree nine makes the blue page limit equivalent to common red
        # degree <=4 on a blue spine. A red spine has the stronger bound <=2.
        spine = (u,v)
        bound(f,common,(2 if fixed.get(spine) is True else 4)-used)
        if spine in ids:
            bound(f,common,2-used,ids[spine])
    def decode(model):
        red = [e for e in all_edges if fixed.get(e) is True or ids.get(e) in model]
        return dict(n=25,red_edges=red)
    return f,decode


def main():
    print('local resources',restrict(memory_mib=512,minimum_mib=160),flush=True)
    paths = sorted((Path.home()/'.elan/toolchains').glob('*/bin/cadical.exe'),reverse=True)
    solver = Path(shutil.which('cadical') or paths[0]).resolve()
    version = subprocess.check_output([str(solver),'--version'],text=True).strip()
    classes = patterns()
    folder = (Path.home()/'.local/share/openresearch/files/book-ramsey/theory-certificates'
              /'three-low-cycles'/os.environ['ORX_RUN_ID'])
    folder.mkdir(parents=True)
    (folder/'orbits.json').write_text(json.dumps(classes))
    print('labelled patterns',sum(c[1] for c in classes),'orbits',len(classes),
          'solver',version,flush=True)
    manifest = dict(solver_version=version,solver_sha256=digest(solver),cases=[])
    deadline = time.monotonic()+420
    for first in reversed(range(len(classes))):
        if free_bytes()<RESERVE or time.monotonic()>deadline:
            break
        formula,decode = instance(classes,first)
        case = solve_formula(folder/f'orbit-{first}',solver,formula,decode,
                             max(1,min(25,deadline-time.monotonic())),
                             dict(orbit=first,first_cycle=classes[first][0]))
        manifest['cases'].append(case)
        (folder/'manifest.json').write_text(json.dumps(manifest,indent=1))
        statuses = [r['status'] for r in manifest['cases']]
        print('orbit',first,case['status'],case.get('lrat'),flush=True)
        print('::orx:: '+json.dumps(dict(phase='completion',step=len(statuses),
              of=len(classes),m=dict(certified_unsat=statuses.count('UNSAT'),
              witness=statuses.count('SAT'),unresolved=len(classes)-statuses.count('UNSAT')-statuses.count('SAT')))),flush=True)
        if case['status']=='SAT':
            break
