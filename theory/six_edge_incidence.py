"""Coordinate the integer search over a table of exterior graphs and histograms."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import json
import os
import shutil
import subprocess
import tempfile
import time

from exact.local_driver import RESERVE, free_bytes, restrict
from theory.five_exterior import PAIRS, minimum_shared


def degree_orbits(graph,h):
    edges = {p for i,p in enumerate(PAIRS) if graph>>i&1}
    adj = [{b for b in range(5) if tuple(sorted((a,b))) in edges} for a in range(5)]
    autos = [p for p in permutations(range(5))
             if all(tuple(sorted((p[a],p[b]))) in edges for a,b in edges)]
    seen = set()
    for ds in product((8,9,10),repeat=5):
        counts = tuple(h[i+1]-ds.count(8+i) for i in range(3))
        if min(counts)<0 or ds in seen:
            continue
        orbit = {tuple(ds[v] for v in p) for p in autos}
        seen.update(orbit)
        valid = True
        for size in range(1,6):
            for q in combinations(range(5),size):
                private = sum(ds[v]-len(adj[v]) for v in q)
                if any(ds[v]-len(adj[v])>4*(ds[v]-7) for v in q):
                    valid=False
                    break
                needed = minimum_shared(size,counts,private)
                cap = sum((2 if b in adj[a] else ds[a]+ds[b]-14)-len(adj[a]&adj[b])
                          for a,b in combinations(q,2))
                if needed is None or needed>cap:
                    valid=False
                    break
            if not valid:
                break
        yield ds,counts,len(orbit),valid


def control(binary):
    # Label all four private columns, then forget the labels.
    rows = list(combinations(range(4),2))
    canonical = {tuple(sorted(sum(1<<i for i,row in enumerate(choice) if z in row)
                              for z in range(4))) for choice in product(rows,repeat=5)}
    count = int(subprocess.check_output([binary,'--control']))
    assert len(canonical)==count
    return len(rows)**5,count


def main(cells=None, output='six-edge-incidence', passes=(4.0,)):
    resources=restrict(memory_mib=375,minimum_mib=110)
    print('resources',resources,flush=True)
    if cells is None:
        cells = [(126,[4,0,n,21-n]) for n in (4,6)]+[(207,[4,1,n,20-n]) for n in (4,6)]
    assert all(sum(h)==25 for _,h in cells)
    base=Path.home()/'.local/share/openresearch/files/book-ramsey/theory-certificates'/output/os.environ['ORX_RUN_ID']
    base.mkdir(parents=True)
    tasks=[]
    for g,h in cells:
        for ds,priv,size,ok in degree_orbits(g,h):
            tasks.append(dict(graph=g,h=h,degrees=ds,private=priv,orbit=size,status='pending' if ok else 'count_excluded'))
    # Visit one degree orbit per cell before starting a second pass.
    pending = [[i for i,r in enumerate(tasks) if r['graph']==g and r['h']==h and r['status']=='pending']
               for g,h in cells]
    ordered=[bucket[j] for j in range(max(map(len,pending),default=0)) for bucket in pending if len(bucket)>j]
    def save():
        (base/'degree-orbits.json').write_text(json.dumps(tasks))
    save()
    with tempfile.TemporaryDirectory() as scratch:
        binary = str(Path(scratch)/('incidence.exe' if os.name=='nt' else 'incidence'))
        compiler = shutil.which('g++') or shutil.which('clang++')
        subprocess.run([compiler,'-O2','-std=c++17','theory/six_edge_incidence.cpp','-o',binary],check=True)
        print('labelled matrices and canonical multisets',control(binary),flush=True)
        print('degree orbits',len(tasks),'after counting',list(map(len,pending)),flush=True)
        start=time.monotonic()
        for seconds in passes:
            for pos,i in enumerate(ordered):
                if free_bytes()<RESERVE or time.monotonic()-start>200: break
                r=tasks[i]
                if r['status'] not in ('pending','time_limit'):
                    continue
                args=[r['graph'],*r['degrees'],*r['private'],seconds]
                r['time_budget']=seconds
                try:
                    data=subprocess.check_output([binary,*map(str,args)],text=True,timeout=seconds+8).split()
                except subprocess.TimeoutExpired:
                    r['status']='time_limit'
                else:
                    assert data[0] in ('row_open','time_limit','excluded')
                    r.update(status=data[0],nodes=int(data[1]),complete_matrices=int(data[2]))
                    if r['status']=='row_open':
                        r['private_masks']=list(map(int,data[3:]))
                        assert len(r['private_masks'])==32 and sum(r['private_masks'])==16
                save()
                if pos%8==0:
                    print('::orx:: '+json.dumps(dict(phase='completion',
                          step=len(ordered)-sum(x['status']=='pending' for x in tasks),of=len(ordered),
                          m=dict(excluded_orbits=sum(x['status'] in ('count_excluded','excluded') for x in tasks)))),flush=True)
    closed=0
    for g,h in cells:
        states=Counter(r['status'] for r in tasks if (r['graph'],r['h'])==(g,h))
        print('cell',g,h,dict(states),flush=True)
        closed+=int(not (set(states)-{'count_excluded','excluded'}))
    print('::orx:: '+json.dumps(dict(phase='completion',step=len(ordered)-sum(r['status']=='pending' for r in tasks),
          of=len(ordered),m=dict(closed_cells=closed,excluded_orbits=sum(r['status'] in ('count_excluded','excluded') for r in tasks)))),flush=True)
