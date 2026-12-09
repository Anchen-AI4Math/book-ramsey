"""Certifying SAT completion for the 37 low-block/cross-incidence designs."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import os
import shutil
import subprocess
import time
import zipfile
from exact.general import at_most, lex_ge
from exact.page_cnf import Formula
from exact.lrat import replay
from exact.local_driver import restrict, free_bytes, RESERVE
from theory.five_low import low_blocks,designs
from verifier import evaluate


def bound(f,values,cap,condition=None):
    if cap>=len(values):
        return
    if cap<0:
        f.clause(*([] if condition is None else [-condition]))
        return
    # The gated counter has its own auxiliaries and is needed only when
    # condition holds. Add the guard to all clauses of this fresh counter.
    start=len(f.clauses)
    at_most(f,values,cap)
    if condition is not None:
        for idx in range(start,len(f.clauses)):
            f.clauses[idx]+=(-condition,)


def interval(f,values,lower,upper):
    bound(f,values,upper)
    bound(f,[-v for v in values],len(values)-lower)


def instance(rows,cols,gaps):
    high=range(len(cols))
    edges=list(combinations(high,2))
    f=Formula(len(edges))
    ids={e:i for i,e in enumerate(edges,1)}
    def edge(i,j):
        return ids[min(i,j),max(i,j)]
    for z,c in enumerate(cols):
        deg=9-c.bit_count()
        interval(f,[edge(z,y) for y in high if y!=z],deg,deg)
        for i,low in enumerate(rows):
            upper=3-(c>>i&1)-(low&c).bit_count()
            values=[edge(z,y) for y in high if y!=z and (cols[y]>>i&1)]
            interval(f,values,max(0,upper-gaps[i]),upper)
    for z,y in edges:
        cross=(cols[z]&cols[y]).bit_count()
        common=[]
        for h in high:
            if h in (z,y):
                continue
            a,b=edge(z,h),edge(y,h)
            term=f.variable()
            f.clause(-a,-b,term)
            f.clause(-term,a)
            f.clause(-term,b)
            common.append(term)
        is_red=edge(z,y)
        bound(f,common,4-cross)
        bound(f,common,2-cross,is_red)
        if cols[z]==cols[y]:
            # A lexicographically greatest upper triangle among labelings
            # within equal column classes satisfies every such transposition.
            lex_ge(f,[(edge(z,h),edge(y,h)) for h in high if h not in (z,y)])
    return f,edges


def digest(p):
    with p.open('rb') as s:
        h=sha256()
        for chunk in iter(lambda:s.read(1<<18),b''):
            h.update(chunk)
    return h.hexdigest()


def run_case(where,solver,rows,cols,gaps,cap):
    where.mkdir()
    f,edges=instance(rows,cols,gaps)
    cnf=where/'formula.cnf'
    proof=where/'proof.lrat'
    model=where/'model.out'
    log=where/'solver.log'
    f.write(cnf)
    result=dict(low=rows,columns=cols,low_residual=gaps,variables=f.variables,
                clauses=len(f.clauses),cnf_sha256=digest(cnf),seed=310,seconds_limit=cap)
    del f
    args=[str(solver),'--plain','--lrat','--no-binary','--no-colors','--seed=310',
          '-c','30000','-w',str(model),str(cnf),str(proof)]
    start=time.monotonic()
    with log.open('wb') as out:
        child=subprocess.Popen(args,stdin=subprocess.DEVNULL,stdout=out,stderr=subprocess.STDOUT)
        try:
            while child.poll() is None:
                try:
                    child.wait(timeout=0.2)
                except subprocess.TimeoutExpired:
                    if (free_bytes()<RESERVE or time.monotonic()-start>cap or
                            (proof.exists() and proof.stat().st_size>32*(1<<20))):
                        child.kill()
                        child.wait()
                        break
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()
    result.update(code=child.returncode,seconds=round(time.monotonic()-start,3),status='UNKNOWN')
    if child.returncode==20:
        result['lrat']=replay(cnf,proof)
        result.update(status='UNSAT',proof_sha256=digest(proof))
    elif child.returncode==10:
        assignment={int(w) for line in model.read_text().splitlines() if line.startswith('v ')
                    for w in line.split()[1:]}
        red=[(i,j) for i,j in combinations(range(5),2) if rows[i]>>j&1]
        red.extend((i,h+5) for h,c in enumerate(cols) for i in range(5) if c>>i&1)
        red.extend((i+5,j+5) for k,(i,j) in enumerate(edges,1) if k in assignment)
        graph=dict(n=25,red_edges=red)
        if evaluate(graph)['violated_spines']:
            raise ValueError('decoded coloring failed verification')
        (where/'witness.json').write_text(json.dumps(graph))
        result['status']='SAT'
    result['solver_command']=args
    (where/'result.json').write_text(json.dumps(result))
    # The committed generator reproduces the formula; retain both it and
    # the actual proof for every certified case, plus the logged metadata.
    with zipfile.ZipFile(where.with_suffix('.zip'),'x',compression=zipfile.ZIP_DEFLATED,
                         compresslevel=1) as archive:
        for p in where.iterdir():
            if p==proof and result['status']!='UNSAT':
                continue
            archive.write(p,p.name)
    # Only remove these generated individual copies after archival.
    for p in where.iterdir():
        p.unlink()
    where.rmdir()
    return result


def main():
    from collections import Counter
    print('local resources',restrict(memory_mib=512,minimum_mib=160),flush=True)
    paths=sorted((Path.home()/'.elan/toolchains').glob('*/bin/cadical.exe'),reverse=True)
    solver=Path(shutil.which('cadical') or paths[0]).resolve()
    version=subprocess.check_output([str(solver),'--version'],text=True).strip()
    print('CaDiCaL',version,digest(solver),flush=True)
    folder=Path.home()/'.local/share/openresearch/files/book-ramsey/theory-certificates/five-low-sat'/os.environ['ORX_RUN_ID']
    folder.mkdir(parents=True,exist_ok=False)
    coverage=json.loads((Path(__file__).parent/'five-low-coverage.json').read_text())
    prev={tuple(r['low']):set(r['eliminated']) for r in coverage}
    cases=[]
    for low,maps in low_blocks():
        for index,(cols,gaps) in enumerate(designs(low,maps)):
            cases.append((index in prev[tuple(low)],low,index,cols,gaps))
    cases.sort()
    deadline=time.monotonic()+270
    statuses=Counter()
    manifest=[]
    for finished,low,index,cols,gaps in cases:
        remaining=deadline-time.monotonic()
        if remaining<1 or free_bytes()<RESERVE:
            break
        label='-'.join(map(str,low))+f'_{index}'
        result=run_case(folder/label,solver,low,cols,gaps,min(5.0,remaining))
        statuses[result['status']]+=1
        manifest.append(dict(case=label,previously_excluded=finished,**result))
        print(json.dumps(dict(case=label,previously_excluded=finished,status=result['status'],
                              seconds=result['seconds'])),flush=True)
        if result['status']=='SAT':
            break
    (folder/'manifest.json').write_text(json.dumps(dict(solver_version=version,solver_sha256=digest(solver),
            total_designs=len(cases),cases=manifest),indent=1),encoding='utf-8')
    print('::orx:: '+json.dumps(dict(phase='completion',step=len(manifest),of=len(cases),
          m={'certified_unsat':statuses['UNSAT'],'witness':statuses['SAT'],
             'unresolved':len(cases)-statuses['SAT']-statuses['UNSAT']})),flush=True)
