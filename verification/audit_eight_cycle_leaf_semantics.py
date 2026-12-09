"""Independently audit the exact graph semantics of the archived eight-cycle leaf."""

from collections import Counter
from hashlib import file_digest
from itertools import combinations
import json
import os
from pathlib import Path

from baseline import baseline
from exact.local_driver import check_pressure, restrict


ARCHIVE_RUN = "fecf4860-536f-4291-bed0-d6caed68fbef"
LEAN_RUN = "987b8c6c-0c78-4b67-9f70-2c67e6d4b3dd"
CYCLE = frozenset(range(8))
OUTSIDE = frozenset(range(16))
RING = tuple(frozenset(((v-1) % 8, (v+1) % 8)) for v in range(8))


def sha(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def progress(phase, step, total, **metrics):
    print("::orx:: " + json.dumps({"phase": phase, "step": step, "of": total, "m": metrics}),
          flush=True)


def read_cnf(path):
    head, *lines = path.read_text(encoding="ascii").splitlines()
    mark, format_name, variables, count = head.split()
    assert (mark, format_name) == ("p", "cnf")
    clauses = []
    for line in lines:
        *row, end = map(int, line.split())
        assert end == 0 and all(0 < abs(lit) <= int(variables) for lit in row)
        clauses.append(tuple(row))
    assert len(clauses) == int(count)
    return int(variables), clauses


def direct_cover(vertices):
    rows = sorted((sum(1 << v for v in row), frozenset(row)) for row in combinations(range(16), 6))
    page_sets = tuple(frozenset(v for v, attachment in enumerate(vertices) if s in attachment)
                      for s in CYCLE)
    assert all(len(group) == 6 for group in page_sets)
    for s, t in combinations(sorted(CYCLE), 2):
        if t in RING[s]:
            assert 1 + len(RING[s] & RING[t]) + len(page_sets[s] & page_sets[t]) <= 2
        else:
            assert len(CYCLE - {s,t} - RING[s] - RING[t]) + len(OUTSIDE - page_sets[s] - page_sets[t]) <= 9

    domains = []
    selectors = {}
    for v, attachment in enumerate(vertices):
        check_pressure()
        outside_others = OUTSIDE - {v}
        allowed = []
        for index, (_, row) in enumerate(rows):
            if v in row or any(vertices[w] == attachment for w in row):
                continue
            for s, pages in enumerate(page_sets):
                if s in attachment:
                    if len(RING[s] & attachment) + len(pages & row) > 2:
                        break
                else:
                    if len(CYCLE - {s} - RING[s] - attachment) + len(outside_others - pages - row) > 9:
                        break
            else:
                literal = 1 + v*len(rows) + index
                allowed.append(literal)
                selectors[literal] = (v, row)
        domains.append(tuple(allowed))
    return domains, selectors, 16*len(rows)


def pair_reason(columns, first, second):
    u, row_u = first
    v, row_v = second
    assert u != v
    red_u, red_v = v in row_u, u in row_v
    if red_u != red_v:
        return "asymmetric_edge"
    if red_u:
        pages = len(columns[u] & columns[v]) + len(row_u & row_v)
        return "red_page_limit" if pages > 2 else None
    pages = 1 + len(CYCLE - columns[u] - columns[v]) + len(OUTSIDE - {u,v} - row_u - row_v)
    return "blue_page_limit" if pages > 9 else None


def replay_rup(path, clauses):
    known = dict(enumerate(clauses, 1))
    result = []
    for line in path.read_text(encoding="ascii").splitlines():
        number, *items = map(int, line.split())
        split = items.index(0)
        added, hints = items[:split], items[split+1:-1]
        assert items[-1] == 0 and number == len(known) + 1 and hints
        assignment = {abs(lit): lit < 0 for lit in added}
        assert len(assignment) == len(added)
        for i, hint in enumerate(hints):
            row = known[hint]
            assert not any(assignment.get(abs(lit)) == (lit > 0) for lit in row)
            unknown = [lit for lit in row if abs(lit) not in assignment]
            if i == len(hints)-1:
                assert not unknown
            else:
                assert len(unknown) == 1
                assignment[abs(unknown[0])] = unknown[0] > 0
        known[number] = tuple(added)
        result.append({"id":number, "added":added, "hints":len(hints)})
    assert result[-1]["added"] == []
    return result


def run():
    limits = restrict(memory_mib=128, minimum_mib=64)
    root = Path.home() / ".local/share/openresearch/files/book-ramsey"
    archive = root / "eight-cycle-outer" / ARCHIVE_RUN
    leaf = archive / "lrat-example"
    lean = root / "lean-eight-cycle-leaf" / LEAN_RUN / "result.json"
    out = root / "eight-cycle-leaf-semantics" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    progress("verify", 0, 1)
    print("1024 five-vertex colourings and K11,11", baseline(), flush=True)
    cnf, proof = leaf/"formula.cnf", leaf/"proof.lrat"
    inputs = {p.name: sha(p) for p in (cnf, proof)}
    report = json.loads(lean.read_bytes())
    assert inputs == report["inputs"]
    record = (archive/"catalogue/designs-02.bin").read_bytes()[:17]
    assert tuple(map(int,(archive/"cases.tsv").read_text().splitlines()[0].split())) == (2,0,record[0],0,3,0)
    columns = tuple(frozenset(s for s in CYCLE if m & (1<<s)) for m in record[1:])
    assert len(columns) == 16 and all(len(col) == 3 for col in columns)
    assert (archive/"trees.bin").read_bytes()[:3] == bytes([1,13,14])
    progress("verify", 1, 1)
    progress("audit", 0, 3)

    variables, clauses = read_cnf(cnf)
    covers, selectors, count = direct_cover(columns)
    assert variables == count and clauses[:16] == covers
    progress("audit", 1, 3, verified_covers=len(covers))
    reasons = Counter()
    for pair in clauses[16:]:
        assert len(pair) == 2 and all(lit < 0 for lit in pair)
        reason = pair_reason(columns, *(selectors[-lit] for lit in pair))
        assert reason, pair
        reasons[reason] += 1
    progress("audit", 2, 3, verified_pair_clauses=sum(reasons.values()))

    additions = replay_rup(proof, clauses)
    assert [entry["added"] for entry in additions] == [[-14618],[-15333],[]]
    nonempty = {row[0] for i, row in enumerate(covers) if i != 1}
    bad = [i for i, row in enumerate(clauses, 1)
           if not any((abs(lit) in nonempty) == (lit > 0) for lit in row)]
    assert bad == [2]
    used = {abs(literal) for c in clauses for literal in c}
    result = {"source_run":ARCHIVE_RUN, "lean_run":LEAN_RUN, "inputs":inputs, "resources":limits,
              "assumptions":{"order":25, "red_cycle_neighbourhood":8, "outside_red_degree":9,
                             "attachments":list(record[1:]), "page_limits":[2,9]},
              "cover_widths":list(map(len,covers)), "incompatible_pair_clauses":dict(reasons),
              "declared_variables":variables, "largest_used_variable":max(used), "used_variables":len(used),
              "rup_steps":additions, "deleted_cover_control":{"clause":2,"true_selectors":sorted(nonempty)},
              "forced_outside_rows":{str(lit):sorted(selectors[lit][1]) for lit in covers[1]}}
    (out/"report.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(result),flush=True)
    progress("audit", 3, 3, verified_clauses=len(clauses), rup_additions=len(additions))