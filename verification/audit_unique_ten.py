"""Rebuild the 113-edge root formulas and check binary positive-hint LRAT.

Run with python -m verification.audit_unique_ten RUN_FOLDER CATALOGUE_FOLDER.
The latter contains the integer profile archive and replay_profiles.py.
"""
from collections import Counter
from hashlib import file_digest
from itertools import combinations
import json
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

from exact.general import at_most, lex_ge
from exact.local_driver import check_pressure, restrict
from exact.page_cnf import Formula


def digest(path):
    with path.open('rb') as stream:
        return file_digest(stream,'sha256').hexdigest()


def component_name(red):
    graph = {v:set() for v in range(1,11)}
    for u,v in red:
        graph[u].add(v)
        graph[v].add(u)
    assert all(len(n)<=2 for n in graph.values())
    unseen = set(graph)
    parts = []
    while unseen:
        component = {min(unseen)}
        queue = list(component)
        while queue:
            for v in graph[queue.pop()] - component:
                component.add(v)
                queue.append(v)
        unseen -= component
        cycle = all(len(graph[v])==2 for v in component)
        parts.append((len(component),cycle))
    return ' '.join(('C' if cyc else 'P')+str(n) for n,cyc in sorted(parts))


def rebuild(red):
    V = range(1,25)
    S = range(1,11)
    pairs = list(combinations(V,2))
    ids = {p:i for i,p in enumerate(pairs,1)}
    def edge(a,b):
        return ids[tuple(sorted((a,b)))]
    f = Formula(len(ids))
    for v in V:
        neighbors = [edge(v,w) for w in V if w!=v]
        degree = 9-int(v in S)
        at_most(f,neighbors,degree)
        at_most(f,[-x for x in neighbors],len(neighbors)-degree)
        # With the root, red codegree <=2 on a red pair and <=5 on a blue pair.
        at_most(f,[edge(v,w) for w in S if w!=v],2 if v in S else 5)
    for a,b in pairs:
        common = []
        for z in V:
            if z in (a,b):
                continue
            x,y = edge(a,z),edge(b,z)
            t = f.variable()
            common.append(t)
            f.clause(-x,-y,t)
            f.clause(-t,x)
            f.clause(-t,y)
        # Other endpoints have degree 9. Their blue red-codegree cap is 4.
        used_root = int(a in S and b in S)
        at_most(f,common,4-used_root)
        start = len(f.clauses)
        at_most(f,common,2-used_root)
        for j in range(start,len(f.clauses)):
            f.clauses[j] += (-ids[a,b],)
    inside = set(combinations(S,2))
    for e in sorted(inside):
        f.clause(ids[e] if e in red else -ids[e])
    # For each red K4 all 21 outsiders touch at most one member.
    # Its degree sum would be at most 12+21, whereas it is at least 36.
    for Q in combinations(V,4):
        sides = list(combinations(Q,2))
        if all(e not in inside or e in red for e in sides):
            f.clause(*(-ids[e] for e in sides if e not in inside))
    for a,b in combinations(range(11,25),2):
        lex_ge(f,[(edge(a,w),edge(b,w)) for w in V if w!=a and w!=b])
    return f


def verify_records(f,raw):
    """Use a single signed assignment per RUP chain and the regenerated clauses."""
    clauses = [None]+f.clauses
    num_initial = len(f.clauses)
    values = [0]*(f.variables+1)
    pos = k = empty = 0
    def read_list():
        nonlocal pos
        output = []
        while True:
            val = shift = 0
            while True:
                if pos>=len(raw) or shift>63:
                    raise ValueError('unterminated LRAT integer')
                byte = raw[pos]
                pos += 1
                val |= (byte&127)<<shift
                if byte<128:
                    break
                shift += 7
            if val==0:
                return output
            assert val!=1
            output.append(-(val//2) if val&1 else val//2)
    while pos<len(raw):
        opcode=raw[pos]
        pos+=1
        row=read_list()
        if opcode==ord('d'):
            for i in row:
                assert 0<i<len(clauses) and clauses[i] is not None
                clauses[i]=None
            continue
        assert opcode==ord('a') and row[0]==len(clauses)
        k+=1
        if k%4096==0:
            check_pressure()
        clause = tuple(row[1:])
        hints = read_list()
        assert hints
        for lit in clause:
            assert 0<abs(lit)<=f.variables
            mark = -k if lit>0 else k
            assert values[abs(lit)]!=-mark
            values[abs(lit)]=mark
        for step,h in enumerate(hints,1):
            assert 0<h<len(clauses) and clauses[h] is not None
            unknown=0
            for lit in clauses[h]:
                val=values[abs(lit)]
                if abs(val)!=k:
                    assert unknown==0
                    unknown=lit
                else:
                    assert (val>0)!=(lit>0)
            if step==len(hints):
                assert unknown==0
            else:
                assert unknown
                values[abs(unknown)]=k if unknown>0 else -k
        clauses.append(clause)
        empty+=int(not clause)
    return dict(steps=k,empty=empty,clauses=num_initial)


def verify_binary(f,proof):
    result=verify_records(f,proof.read_bytes())
    assert result['empty']>0
    return result


def audit(folder,catalogue):
    restrict(320,110)
    checker=runpy.run_path(str(catalogue/'replay_profiles.py'))
    library=json.loads((catalogue/'degree10-profiles.json').read_bytes())
    assert set(library)==checker['all_profiles'](10)
    for name,entry in library.items():
        checker['verify_one'](10,name,entry)
    open_names={key for key,entry in library.items() if entry['reason']=='open'}
    manifest=json.loads((folder/'manifest.json').read_bytes())
    profiles=json.loads((folder/'unique-ten-profiles.json').read_bytes())
    assert len(profiles)==len(manifest['profiles'])==len(open_names)==8
    seen=set()
    results=[]
    with TemporaryDirectory() as temporary:
        tiny=Formula(1)
        tiny.clause(1)
        tiny.clause(-1)
        toy=Path(temporary)/'control.lrat'
        toy.write_bytes(b'a\x06\x00\x02\x04\x00')
        assert verify_binary(tiny,toy)['empty']==1
        for damaged in (b'a\x06\x00\x02\x04', b'a\x06\x00\x02\x02\x00'):
            toy.write_bytes(damaged)
            try:
                verify_binary(tiny,toy)
            except (ValueError,AssertionError):
                pass
            else:
                raise ValueError('Malformed control proof accepted')
        scratch=Path(temporary)/'rebuilt.cnf'
        for profile,record in zip(profiles,manifest['profiles']):
            name=profile['profile']
            red=set(map(tuple,profile['red_inside']))
            assert name==record['profile']==component_name(red) and name not in seen
            seen.add(name)
            sub=folder/f"profile-{record['index']:02d}"
            f=rebuild(red)
            f.write(scratch)
            assert digest(scratch)==digest(sub/'formula.cnf')==record['cnf_sha256']
            assert digest(sub/'proof.lrat')==record['proof_sha256']
            result=verify_binary(f,sub/'proof.lrat')
            assert record['lrat']==dict(lrat_additions=result['steps'],cnf_clauses=result['clauses'])
            results.append(dict(profile=name,**result))
            del f
    assert seen==open_names
    out=dict(catalogue=dict(Counter(r['reason'] for r in library.values())),profiles=results,
             total_steps=sum(r['steps'] for r in results),total_empty=sum(r['empty'] for r in results))
    (folder/'quartz-audit.json').write_text(json.dumps(out,indent=2))
    print(out)


if __name__=='__main__':
    audit(*map(Path,sys.argv[1:]))
