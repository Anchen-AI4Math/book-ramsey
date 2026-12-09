"""Independently reconstruct the eight 114-edge CNFs and verify their LRAT files.

Pass the original eight-profile run directory, the successful 60-second retry
directory, and the maximum-degree-9-11 integer profile archive, in that order.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

from exact.local_driver import restrict
from exact.page_cnf import Formula
from verification.audit_unique_ten import component_name, digest, verify_binary


def bounded(f, inputs, bound):
    """Carry a prefix's j-th true input. An additional input after bound is forbidden."""
    previous=[]
    for position,lit in enumerate(inputs):
        if len(previous)==bound:
            f.clause(-lit,-previous[-1])
        if position+1==len(inputs):
            return
        current=[f.variable() for _ in range(min(position+1,bound))]
        for j,new in enumerate(current):
            if j<len(previous):
                f.clause(-previous[j],new)
            if j:
                f.clause(-lit,-previous[j-1],new)
            else:
                f.clause(-lit,new)
        previous=current


def exact(f,terms,k):
    bounded(f,terms,k)
    bounded(f,[-x for x in terms],len(terms)-k)


def build(red, *, flexible_degrees=False):
    people=range(25)
    edges=list(combinations(people,2))
    ids={p:i for i,p in enumerate(edges,1)}
    f=Formula(len(edges))
    pages={p:([],[]) for p in edges}
    for three in combinations(people,3):
        sides=list(combinations(three,2))
        for color,sign in enumerate((1,-1)):
            flags=[sign*ids[e] for e in sides]
            triangle=f.variable()
            f.clause(*[-x for x in flags],triangle)
            for side,flag in zip(sides,flags):
                f.clause(-triangle,flag)
                pages[side][color].append(triangle)
    for r,b in pages.values():
        bounded(f,r,2)
        bounded(f,b,9)
    fixed={p:int(p in red) for p in combinations(range(1,11),2)}
    fixed.update({(0,v):int(v<=10) for v in range(1,25)})
    for edge,val in fixed.items():
        f.clause(ids[edge] if val else -ids[edge])
    def var(u,v):
        return ids[tuple(sorted((u,v)))]
    if flexible_degrees:
        for v in range(1,25):
            incident = [var(v,w) for w in people if w!=v]
            bounded(f,incident,10)
            bounded(f,[-lit for lit in incident],17)
            if v>10:
                # The other 13 blue neighbors of 0 contain <=9 blue neighbors of v.
                bounded(f,[-var(v,w) for w in range(11,25) if w!=v],9)
    else:
        high=[]
        for v in range(1,25):
            mark=f.variable()
            high.append(mark)
            # degree(v)+(1-mark)=10, so red degree is 9+mark.
            exact(f,[var(v,w) for w in people if w!=v]+[-mark],10)
        exact(f,high,2)
        # Every outsider touches at most one member of a red K4. Hence
        # its degree sum would be <=33, incompatible with minimum degree 9.
        for four in combinations(people,4):
            sides=list(combinations(four,2))
            if any(fixed.get(p)==0 for p in sides):
                continue
            f.clause(*[-ids[p] for p in sides if p not in fixed])
    # All transpositions of the root's 14 blue neighbors preserve the fixed
    # colours. Pick the lexicographically largest upper-triangular edge list.
    for a,b in combinations(range(11,25),2):
        previous=[]
        coordinates=[w for w in range(1,25) if w!=a and w!=b]
        for j,v in enumerate(coordinates):
            x,y=var(a,v),var(b,v)
            f.clause(*previous,x,-y)
            if j+1<len(coordinates):
                equal=f.variable()
                f.clause(*previous,-x,-y,equal)
                f.clause(*previous,x,y,equal)
                previous=[-equal]
    return f


def audit(original,retry,catalogue):
    print('resources',restrict(360,170),flush=True)
    names=json.loads((catalogue/'degree10-profiles.json').read_bytes())
    tools=runpy.run_path(str(catalogue/'replay_profiles.py'))
    assert set(names)==tools['all_profiles'](10)
    for name,entry in names.items():
        tools['verify_one'](10,name,entry)
    open_names={key for key,v in names.items() if v['reason']=='open'}
    first=json.loads((original/'manifest.json').read_bytes())
    last=json.loads((retry/'manifest.json').read_bytes())
    assert first['histogram']==last['histogram']==[0,0,22,3]
    selected={r['index']:(original,r) for r in first['profiles'] if r['status']=='UNSAT'}
    for r in last['profiles']:
        assert r['status']=='UNSAT' and r['index'] not in selected
        selected[r['index']]=(retry,r)
    assert set(selected)==set(range(1,9))
    roots=json.loads((original/'unique-ten-profiles.json').read_bytes())
    assert roots==json.loads((retry/'unique-ten-profiles.json').read_bytes())
    assert len(roots)==8 and open_names=={r['profile'] for r in roots}
    result=[]
    with TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'rebuilt.cnf'
        for i,profile in enumerate(roots,1):
            folder,record=selected[i]
            case=folder/f'profile-{i:02d}'
            red=set(map(tuple,profile['red_inside']))
            assert component_name(red)==profile['profile']==record['profile']
            f=build(red)
            f.write(cnf)
            sha=digest(cnf)
            proof=case/'proof.lrat'
            assert sha==record['cnf_sha256']==digest(case/'formula.cnf')
            assert digest(proof)==record['proof_sha256']
            checked=verify_binary(f,proof)
            assert checked['steps']==record['lrat']['lrat_additions'] and checked['empty']==1
            result.append(dict(index=i,profile=profile['profile'],run=folder.name,cnf_sha256=sha,
                               proof_sha256=record['proof_sha256'],**checked))
            del f
    joint=json.loads((retry/'combined-114-edge-coverage.json').read_bytes())
    assert result==joint['profiles']
    report=dict(catalogue=dict(Counter(x['reason'] for x in names.values())),profiles=result,
                total_steps=sum(r['steps'] for r in result),empty_clauses=sum(r['empty'] for r in result),
                combined_coverage_sha256=digest(retry/'combined-114-edge-coverage.json'))
    (retry/'quartz-114-audit.json').write_text(json.dumps(report,indent=2))
    print(report['catalogue'],report['total_steps'],report['empty_clauses'])


if __name__=='__main__':
    audit(*map(Path,sys.argv[1:]))
