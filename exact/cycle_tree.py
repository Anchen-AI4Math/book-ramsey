"""Direct colored-page verification and optional CNF/LRAT export of an exterior row tree."""

import argparse
from functools import lru_cache
from pathlib import Path

from .lrat import replay


ROWS = tuple(m for m in range(1 << 16) if m.bit_count() == 6)
ALL = (1 << len(ROWS)) - 1
HAS = tuple(sum(1 << k for k, row in enumerate(ROWS) if row & (1 << v)) for v in range(16))


def bits(word):
    while word:
        bit = word & -word
        yield bit.bit_length()-1
        word ^= bit


@lru_cache(maxsize=3072)
def cutoffs(column):
    """Return, as bit sets of rows, the sets meeting this subset at most 0,…,5 times."""
    above = [ALL] + [0]*6
    for v in bits(column):
        for level in range(6,0,-1):
            above[level] |= above[level-1] & HAS[v]
    return tuple(ALL ^ above[c] for c in range(1,7))


def at_most(column, cap):
    if cap < 0:
        return 0
    if cap >= 6:
        return ALL
    return cutoffs(column)[cap]


def columns_of(groups):
    return [sum(1 << j for j,g in enumerate(groups) if g & (1 << s)) for s in range(8)]


def initial_row(groups, columns, t):
    red_s=groups[t]
    options=ALL ^ HAS[t]
    for j,other in enumerate(groups):
        if j!=t and red_s==other:
            options &= ALL ^ HAS[j]
    for s,column in enumerate(columns):
        ring=(1 << ((s+7)%8)) | (1 << ((s+1)%8))
        if red_s & (1 << s):
            outside_cap=2-(red_s & ring).bit_count()
        else:
            blue_in_cycle=((255 ^ (ring | (1 << s))) & (255 ^ red_s)).bit_count()
            # The other 15 exterior points contain six red neighbors of each endpoint.
            outside_cap=9-blue_in_cycle-(15-6-6)
        options &= at_most(column,outside_cap)
    return options


def initial(groups):
    columns=columns_of(groups)
    return [initial_row(groups,columns,t) for t in range(16)]


def intersect_limit(first, second, red):
    if red:
        return 2-(first&second).bit_count()
    # One blue root; all cycle vertices outside the union are blue pages.
    blue_in_cycle = (255 ^ (first | second)).bit_count()
    return 9-1-blue_in_cycle-(14-6-6)


def next_domains(groups, domains, remaining, v, row):
    newer = list(domains)
    for j in bits(remaining):
        red = bool(row & (1 << j))
        newer[j] &= HAS[v] if red else ALL ^ HAS[v]
        newer[j] &= at_most(row, intersect_limit(groups[v],groups[j],red))
    return newer


def check_tree(groups, trail):
    position = 0
    base = {}
    columns = columns_of(groups)
    assigned = []
    def visit(remaining):
        nonlocal position
        if not remaining or position >= len(trail):
            raise ValueError("Unrefuted completion or premature end of proof")
        v = trail[position]
        position += 1
        if v>=16 or not remaining & (1 << v):
            raise ValueError("Invalid split vertex")
        if v not in base:
            base[v]=initial_row(groups,columns,v)
        options=base[v]
        for j,row in assigned:
            red=bool(row & (1<<v))
            options &= HAS[j] if red else ALL ^ HAS[j]
            options &= at_most(row,intersect_limit(groups[v],groups[j],red))
        left = remaining ^ (1 << v)
        for k in bits(options):
            assigned.append((v,ROWS[k]))
            visit(left)
            assigned.pop()
    visit(65535)
    if position != len(trail):
        raise ValueError("Extra bytes after root refutation")
    return position


def literal(v, k):
    return 1+v*len(ROWS)+k


def incompatible(groups, i, k, j, other):
    first, second = ROWS[k], ROWS[other]
    red = bool(first & (1 << j))
    if red != bool(second & (1 << i)):
        return True
    return (first & second).bit_count() > intersect_limit(groups[i],groups[j],red)


def export_lrat(groups, trail, out):
    """Rows are positive selectors. Each used incompatible pair yields a binary input clause."""
    check_tree(groups,trail)
    base = initial(groups)
    clauses = [tuple(literal(i,k) for k in bits(dom)) for i,dom in enumerate(base)]
    binary_ids = {}
    derived = []
    position = 0
    def prove(remaining, domains, assigned):
        nonlocal position
        v=trail[position]
        position+=1
        left=remaining^(1<<v)
        hints=[]
        for k in bits(base[v]):
            if domains[v] & (1 << k):
                newer=next_domains(groups,domains,left,v,ROWS[k])
                hints.append(prove(left,newer,assigned+[(v,k)]))
            else:
                other=next((literal(j,q) for j,q in assigned if incompatible(groups,v,k,j,q)),None)
                if other is None:
                    raise ValueError("Missing pair-conflict witness")
                key=tuple(sorted((-other,-literal(v,k))))
                if key not in binary_ids:
                    clauses.append(key)
                    binary_ids[key]=len(clauses)
                hints.append(binary_ids[key])
        hints.append(v+1)
        derived.append(([-literal(j,q) for j,q in assigned],hints))
        return -len(derived)
    prove(65535,base,[])
    out.mkdir(parents=True,exist_ok=False)
    cnf,proof=out/"formula.cnf",out/"proof.lrat"
    with cnf.open("w",encoding="ascii",newline="\n") as stream:
        print("p cnf",16*len(ROWS),len(clauses),file=stream)
        for clause in clauses:
            print(*clause,0,file=stream)
    with proof.open("w",encoding="ascii",newline="\n") as stream:
        for i,(clause,hints) in enumerate(derived,1):
            concrete=[h if h>0 else len(clauses)-h for h in hints]
            print(len(clauses)+i,*clause,0,*concrete,0,file=stream)
    return replay(cnf,proof)


def case_rows(directory):
    with (directory/"cases.tsv").open(encoding="ascii") as stream:
        for line in stream:
            row=tuple(map(int,line.split()))
            if len(row)!=6:
                raise ValueError("Incomplete completion record")
            yield row


def masks_for(directory,e,index):
    with (directory/"catalogue"/f"designs-{e:02d}.bin").open("rb") as stream:
        stream.seek(17*index)
        data=stream.read(17)
        if len(data)!=17:
            raise ValueError("Missing attachment design")
        return data[0],tuple(data[1:])


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    parser.add_argument("multiplicity",type=int)
    parser.add_argument("index",type=int)
    parser.add_argument("--lrat",type=Path)
    args=parser.parse_args()
    from .local_driver import restrict
    print(restrict(memory_mib=160,minimum_mib=80),flush=True)
    e,i,weight,status,n,offset=next(row for row in case_rows(args.directory)
                                    if row[:2]==(args.multiplicity,args.index))
    if status!=0:
        raise ValueError("This record does not claim an exclusion")
    actual,gs=masks_for(args.directory,e,i)
    if actual!=weight:
        raise ValueError("Attachment weight mismatch")
    with (args.directory/"trees.bin").open("rb") as stream:
        stream.seek(offset)
        cert=stream.read(n)
    print(export_lrat(gs,cert,args.lrat) if args.lrat else {"nodes":check_tree(gs,cert)})
