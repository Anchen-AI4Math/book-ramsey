"""Bounded complete-graph search across the 78 surviving low-clique cells."""
from collections import Counter
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from exact.local_driver import RESERVE, free_bytes, restrict
from theory.pendant_reciprocal import solve_orbit
from theory.six_edge_incidence import control, degree_orbits


def main():
    print('resources',restrict(memory_mib=375,minimum_mib=120),flush=True)
    cells=json.loads(Path('theory/four-clique-remaining-cells.json').read_text())
    assert len(cells)==len({(c['graph'],tuple(c['h'])) for c in cells})==78
    assert all(c['graph'].bit_count()<=4 and sum(c['h'])==25 and c['h'][0]==4 for c in cells)
    folder=Path.home()/'.local/share/openresearch/files/book-ramsey/theory-certificates/four-clique-remainder'/os.environ['ORX_RUN_ID']
    folder.mkdir(parents=True)
    records=[]
    buckets=[]
    for c in cells:
        pending=[]
        for degrees,private,multiplicity,test in degree_orbits(c['graph'],c['h']):
            if test:
                pending.append(len(records))
            records.append(dict(**c,degrees=degrees,private=private,orbit=multiplicity,
                           status='pending' if test else 'count_excluded'))
        buckets.append(pending)
    assert len(records)==1312 and sum(map(len,buckets))==582
    order=[b[i] for i in range(max(map(len,buckets))) for b in buckets if len(b)>i]
    def save():
        path=folder/'degree-orbits.json'
        temp=path.with_suffix('.tmp')
        temp.write_text(json.dumps(records))
        temp.replace(path)
    def summary():
        status=Counter(r['status'] for r in records)
        incomplete={(r['graph'],tuple(r['h'])) for r in records
                    if r['status'] not in ('excluded','count_excluded')}
        m=dict(excluded_cells=len(cells)-len(incomplete),
               excluded_orbits=status['count_excluded']+status['excluded'],witnesses=status['witness'])
        print('::orx:: '+json.dumps(dict(phase='completion',step=len(order)-status['pending'],
                                        of=len(order),m=m)),flush=True)
        return dict(m,states=dict(status))
    save()
    with tempfile.TemporaryDirectory() as temp:
        binary=str(Path(temp)/('incidence.exe' if os.name=='nt' else 'incidence'))
        compiler=shutil.which('g++') or shutil.which('clang++')
        subprocess.run([compiler,'-std=c++17','-O2','theory/six_edge_incidence.cpp','-o',binary],check=True)
        print('labelled and canonical controls',control(binary),flush=True)
        checks=0
        stop=time.monotonic()+175
        for budget in (.12,.8,5.0):
            for i in order:
                if time.monotonic()>=stop or free_bytes()<RESERVE:
                    break
                r=records[i]
                if r['status'] not in ('pending','time_limit','resource_limit'):
                    continue
                out=solve_orbit(binary,r['graph'],r['degrees'],r['private'],r['h'],budget,folder)
                r.update(out,time_budget=budget)
                checks+=1
                if checks%24==0 or r['status']=='witness':
                    save()
                    summary()
                if r['status']=='witness':
                    break
            if any(r['status']=='witness' for r in records):
                break
    save()
    result=summary()
    (folder/'summary.json').write_text(json.dumps(result,indent=2))
    print('final',result,flush=True)
