"""Check the two remaining degree orbits using simultaneous private rows."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
from itertools import combinations

from exact.local_driver import RESERVE, free_bytes, restrict
from theory.six_edge_incidence import control
from verifier import evaluate


def reconstruct(mask_counts, groups, rows, expected, exterior=62, exterior_degrees=(9,9,9,9,10)):
    masks=[m for m,count in enumerate(mask_counts) for _ in range(count)]
    assert len(masks)==16 and sum(g.bit_count() for g in groups)==16
    assert all(sum(g>>i&1 for g in groups)==1 for i in range(16))
    red=list(combinations(range(4),2))
    red += [(4+a,4+b) for j,(a,b) in enumerate(combinations(range(5),2)) if exterior>>j&1]
    for i,m in enumerate(masks):
        red.extend((r,9+i) for r,g in enumerate(groups) if g>>i&1)
        red.extend((4+e,9+i) for e in range(5) if m>>e&1)
        assert not (rows[i]>>i&1)
        for j in range(i):
            assert (rows[i]>>j&1)==(rows[j]>>i&1)
            if rows[i]>>j&1:
                red.append((9+j,9+i))
    graph={'n':25,'red_edges':red}
    assert [sum(v in edge for edge in red) for v in range(4,9)]==list(exterior_degrees)
    ds=[sum(v in edge for edge in red) for v in range(25)]
    assert [ds.count(d) for d in (7,8,9,10)]==expected
    score=evaluate(graph)
    assert score['violated_spines']==0
    return graph,score


def solve_orbit(binary,exterior,degrees,private,hist,seconds,folder):
    args=[exterior,*degrees,*private,seconds,'--reciprocal']
    rec=dict(h=hist,degrees=degrees,graph=exterior,private=private)
    with subprocess.Popen([binary,*map(str,args)],stdout=subprocess.PIPE,text=True) as child:
        until=time.monotonic()+seconds+3
        while True:
            try:
                out=child.communicate(timeout=.25)[0]
                if child.returncode:
                    raise RuntimeError(f'incidence engine exit {child.returncode}')
                break
            except subprocess.TimeoutExpired:
                if free_bytes()<RESERVE or time.monotonic()>until:
                    child.kill()
                    child.communicate()
                    return dict(rec,status='resource_limit')
    lines=out.splitlines()
    head=lines[0].split()
    assert head[0] in ('row_open','excluded','time_limit')
    partitions,nodes,skips=map(int,lines[1].split())
    rec.update(status=head[0],incidence_nodes=int(head[1]),incidence_leaves=int(head[2]),
               group_partitions=partitions,row_nodes=nodes,symmetry_skips=skips)
    if head[0]=='row_open':
        assignment=list(map(int,lines[2].split()))
        graph,score=reconstruct(list(map(int,head[3:])),assignment[:4],assignment[4:],
                                hist,exterior,degrees)
        label='-'.join(map(str,[exterior,*degrees,*hist]))
        (folder/f'witness-{label}.json').write_text(json.dumps(graph))
        rec.update(status='witness',verification=score)
    return rec


def main():
    print('resources',restrict(memory_mib=375,minimum_mib=120),flush=True)
    folder=Path.home()/'.local/share/openresearch/files/book-ramsey/theory-certificates/pendant-reciprocal'/os.environ['ORX_RUN_ID']
    folder.mkdir(parents=True)
    results=[]
    with tempfile.TemporaryDirectory() as temp:
        binary=str(Path(temp)/('incidence.exe' if os.name=='nt' else 'incidence'))
        compiler=shutil.which('g++') or shutil.which('clang++')
        subprocess.run([compiler,'-std=c++17','-O2','theory/six_edge_incidence.cpp','-o',binary],check=True)
        print('incidence control',control(binary),'three reciprocal-row controls passed',flush=True)
        for hist9 in (8,10):
            if free_bytes()<RESERVE: break
            hist=[4,0,hist9,21-hist9]
            private=[0,hist9-4,20-hist9]
            rec=solve_orbit(binary,62,[9,9,9,9,10],private,hist,65,folder)
            results.append(rec)
            (folder/'results.json').write_text(json.dumps(results,indent=2))
            print(json.dumps(rec),flush=True)
            print('::orx:: '+json.dumps(dict(phase='completion',step=len(results),of=2,
                  m=dict(closed_orbits=sum(r['status']=='excluded' for r in results),
                         witnesses=sum(r['status']=='witness' for r in results)))),flush=True)
