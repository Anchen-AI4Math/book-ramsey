"""Degree-eight triangle with two double attachments in the 111-red-edge branch."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import comb
import os
from pathlib import Path
import time

from .cycle_census import checksum
from .cyclic import triangle_score, write_json
from .local_driver import RESERVE, free_bytes, restrict


GROUPS = (tuple(range(4)), tuple(range(4, 9)), tuple(range(9, 14)), tuple(range(14, 20)))
X, B, C, E = GROUPS
A0, B0, C0, P, Q = range(20, 25)
CORE = tuple(range(20, 25))
PAIRS = tuple(combinations(range(25), 2))
DEG = (9,) * 20 + (8, 8, 8, 9, 9)
TYPES = tuple(g for g, group in enumerate(GROUPS) for _ in group)
FREE = (1 << 20) - 1


def mask(items):
    return sum(1 << x for x in items)


GROUP_MASKS = tuple(map(mask, GROUPS))


def indices(m):
    while m:
        bit = m & -m
        yield bit.bit_length() - 1
        m ^= bit


def cap(x, y, red):
    return 2 if red else DEG[x] + DEG[y] - 14


def red(adj, x, y):
    adj[x] |= 1 << y
    adj[y] |= 1 << x


def five_edges(shape):
    if shape == "path":
        return ((0, 1), (1, 2), (2, 3), (3, 4))
    return ((1, 2), (2, 3), (3, 4), (4, 1))


def skeletons():
    types = [(s, k) for s, n in (("cycle", 2), ("path", 5)) for k in range(n)]
    for (shape_b, i), (shape_c, j) in combinations_with_replacement(types, 2):
        for overlap in (2, 3):
            if 1 + overlap + (i == 0) + (j == 0) <= 4:
                yield shape_b, i, shape_c, j, overlap


def fixed_rows(case):
    shape_b, i, shape_c, j, t = case
    adj = [0] * 25
    for u, v in combinations((A0, B0, C0), 2):
        red(adj, u, v)
    for u, group in ((A0, (*X, P, Q)), (B0, (*B, P)), (C0, (*C, Q))):
        for v in group:
            red(adj, u, v)
    for group, shape in ((B, shape_b), (C, shape_c)):
        for u, v in five_edges(shape):
            red(adj, group[u], group[v])
    for u, v in zip(X, X[1:]):
        red(adj, u, v)
    for v in (X[0], B[0], C[j], *E[:4]):
        red(adj, P, v)
    for v in (X[-1], C[0], B[i], *E[:t], *E[4:4 + (4 - t)]):
        red(adj, Q, v)
    assert all(adj[f].bit_count() == DEG[f] for f in CORE)
    return tuple(adj)


def flag_orbits(shape, i):
    edges = {tuple(sorted(e)) for e in five_edges(shape)}
    moves = [p for p in permutations(range(5)) if p[0] == 0 and p[i] == i
             and {tuple(sorted((p[u], p[v]))) for u, v in edges} == edges]
    orbits = {tuple(sorted({p[k] for p in moves})) for k in range(5)}
    assert sum(map(len, orbits)) == 5
    return sorted((o[0], len(o)) for o in orbits)


def attachments(case):
    s, i, t, j, _ = case
    for (b, wb), (c, wc) in product(flag_orbits(s, i), flag_orbits(t, j)):
        yield B[b], C[c], wb * wc


def counts_to_groups(case, known, flags):
    endpoint_b = B[-1] if case[0] == "path" else B[0]
    endpoint_c = C[-1] if case[2] == "path" else C[0]
    rows = []
    for x in range(20):
        singles = int(x not in E)
        p = known[P] >> x & 1
        q = known[Q] >> x & 1
        nx = 3 - singles - p - q - (x in flags)
        nb = 3 - singles - p - (x == endpoint_b)
        nc = 3 - singles - q - (x == endpoint_c)
        ne = 9 - singles - p - q - nx - nb - nc
        rows.append((nx, nb, nc, ne))
    return rows + [tuple((known[f] & g).bit_count() for g in GROUP_MASKS) for f in CORE]


def margins(known, targets):
    for x in range(20):
        for g, group in enumerate(GROUPS):
            n = targets[x][g]
            if not 0 <= n <= len(group) - (x in group):
                return ("degree", x, g, n)
            if x in group and g < 3 and n != (known[x] & GROUP_MASKS[g]).bit_count():
                return ("fixed degree", x, g)
    for g, group in enumerate(GROUPS):
        for h in range(g, 4):
            other = GROUPS[h]
            total = sum(targets[x][h] for x in group)
            reverse = sum(targets[x][g] for x in other)
            if total != reverse or (h == g and total % 2):
                return ("handshake", g, h, total, reverse)
            if g == h:
                required = sum(comb(row[g], 2) for row in targets)
                bound = 4 * comb(len(group), 2) - total
            else:
                required = sum(row[g] * row[h] for row in targets)
                bound = 4 * len(group) * len(other) - 2 * total
            if required > bound:
                return ("two-step", g, h, required, bound)
    return None


def fixed_pair_failure(known):
    for x, y in combinations(CORE, 2):
        actual = (known[x] & known[y]).bit_count()
        bound = cap(x, y, known[x] >> y & 1)
        if actual > bound:
            return ("fixed pair", x, y, actual, bound)
    return None


def row_choices(x, known, targets):
    choices = []
    for g, group in enumerate(GROUPS):
        if g == TYPES[x] and g < 3:
            choices.append([known[x] & GROUP_MASKS[g]])
        else:
            choices.append([mask(vs) for vs in combinations((v for v in group if v != x), targets[x][g])])
    return choices


def row_domain(x, known, targets):
    fixed = known[x] & ~FREE
    choices = row_choices(x, known, targets)
    for parts in product(*choices):
        row = fixed | parts[0] | parts[1] | parts[2] | parts[3]
        if any((row & known[f]).bit_count() > cap(x, f, row >> f & 1) for f in CORE):
            continue
        # A partially fixed row supplies a lower bound on the final codegree.
        if any((row & known[y]).bit_count() > (2 if row >> y & 1 else 4)
               for y in range(20) if x != y):
            continue
        neighbors = tuple(indices(row))
        # Add common-red counts between x and every other point in each group.
        if all(sum(targets[z][g] for z in neighbors) - DEG[x] * (x in group)
               <= 4 * (len(group) - (x in group)) - 2 * targets[x][g]
               for g, group in enumerate(GROUPS)):
            yield row


def direct_domain(x, known, targets):
    """Rebuild the same row domain, using blue outside the union on fixed spines."""
    choices = row_choices(x, known, targets)
    full = (1 << 25) - 1
    for parts in product(*choices):
        row = (known[x] & ~FREE) | parts[0] | parts[1] | parts[2] | parts[3]
        valid = True
        for y in range(25):
            if y == x:
                continue
            if row >> y & 1:
                valid = (row & known[y]).bit_count() <= 2
            elif y >= 20:
                valid = (full & ~(row | known[y] | 1 << x | 1 << y)).bit_count() <= 9
            else:
                valid = (row & known[y]).bit_count() <= 4
            if not valid:
                break
        if valid:
            for g, group in enumerate(GROUPS):
                used = sum(targets[z][g] - int(x in group) for z in indices(row))
                capacity = sum((2 if row >> y & 1 else 4) for y in group if y != x)
                if used > capacity:
                    valid = False
                    break
        if valid:
            yield row


def compatible(x, row, y, other):
    spine = row >> y & 1
    return (other >> x & 1) == spine and (row & other).bit_count() <= (2 if spine else 4)


def complete(known, targets, lookup, deadline, max_nodes=6000):
    # Check the shortest unfiltered domains first. Often one row already contradicts the margins.
    def size(x):
        n = 1
        for g, group in enumerate(GROUPS):
            if x not in group or g == 3:
                n *= comb(len(group) - (x in group), targets[x][g])
        return n
    initial = {}
    for x in sorted(range(20), key=size):
        if time.monotonic() >= deadline or free_bytes() < RESERVE:
            return "unknown", (), None
        initial[x] = lookup(x)
        if not initial[x]:
            return "tree", (x,), None
    trace = []
    solution = {}

    def visit(domains):
        if not domains:
            return dict(solution)
        if len(trace) >= max_nodes or (len(trace) % 64 == 0 and
                                      (time.monotonic() >= deadline or free_bytes() < RESERVE)):
            raise TimeoutError
        x = min(domains, key=lambda v: len(domains[v]))
        trace.append(x)
        for row in domains[x]:
            solution[x] = row
            rest = {y: [r for r in vals if compatible(x, row, y, r)]
                    for y, vals in domains.items() if y != x}
            result = visit(rest)
            if result is not None:
                return result
        return None
    try:
        answer = visit(initial)
    except TimeoutError:
        return "unknown", (), None
    return ("witness", (), answer) if answer is not None else ("tree", tuple(trace), None)


def replay(known, targets, trace, lookup, deadline=None):
    position = 0
    active = {}
    full = (1 << 25) - 1

    def visit():
        nonlocal position
        if position == len(trace):
            raise ValueError("Incomplete emptiness certificate")
        if position % 64 == 0 and (free_bytes() < RESERVE or
                                   (deadline is not None and time.monotonic() >= deadline)):
            raise TimeoutError("Row replay reached its resource limit")
        x = trace[position]
        position += 1
        if not 0 <= x < 20 or x in active:
            raise ValueError("Invalid proof pivot")
        for row in lookup(x):
            for y, other in active.items():
                if (row >> y & 1) != (other >> x & 1):
                    break
                if row >> y & 1:
                    if (row & other).bit_count() > 2:
                        break
                elif (full & ~(row | other | 1 << y | 1 << x)).bit_count() > 9:
                    break
            else:
                active[x] = row
                visit()
                del active[x]
    visit()
    if position != len(trace):
        raise ValueError("Trailing proof pivots")
    return position


def witness_graph(known, solution):
    from verifier import evaluate
    adj = [solution[x] if x < 20 else known[x] for x in range(25)]
    edges = [[u, v] for u, v in PAIRS if adj[u] >> v & 1]
    graph = {"n": 25, "red_edges": edges}
    if (any((adj[u] >> v & 1) != (adj[v] >> u & 1) for u, v in PAIRS)
            or any(adj[u].bit_count() != DEG[u] for u in range(25))
            or len(edges) != 111 or evaluate(graph, 3, 10)["violated_spines"]
            or triangle_score(graph, 3, 10) != (0, 0)):
        raise ValueError("Decoded graph failed the independent book checks")
    return graph


def controls():
    # Check the group two-walk identities and complement formula on all five-point colorings.
    group_sets = ((0, 1), (2, 3, 4))
    for bits in range(1024):
        adj = [0] * 5
        for bit, (u, v) in enumerate(combinations(range(5), 2)):
            if bits >> bit & 1:
                red(adj, u, v)
        for x, y in combinations(range(5), 2):
            if not adj[x] >> y & 1:
                pages = (31 & ~(adj[x] | adj[y] | 1 << x | 1 << y)).bit_count()
                assert pages == 3 - adj[x].bit_count() - adj[y].bit_count() + (adj[x] & adj[y]).bit_count()
        d = [[(adj[z] & mask(group)).bit_count() for group in group_sets] for z in range(5)]
        for g, group in enumerate(group_sets):
            assert sum(comb(r[g], 2) for r in d) == sum((adj[x] & adj[y]).bit_count() for x, y in combinations(group, 2))
            for x in range(5):
                assert (sum(d[z][g] - int(x in group) for z in indices(adj[x]))
                        == sum((adj[x] & adj[y]).bit_count() for y in group if y != x))
        assert sum(r[0] * r[1] for r in d) == sum((adj[x] & adj[y]).bit_count() for x in group_sets[0] for y in group_sets[1])
    cases = list(skeletons())
    assert Counter(c[-1] for c in cases) == {2: 25, 3: 15}
    assert all(sum(w for _, _, w in attachments(c)) == 25 for c in cases)
    return len(cases)


def explore(out, seconds=150):
    out.mkdir(parents=True, exist_ok=False)
    (out / "coverage.md").write_bytes(Path(__file__).with_name("triangle-five-proof.md").read_bytes())
    cases = list(skeletons())
    write_json(out / "skeletons.json", cases)
    start = time.monotonic()
    deadline = start + seconds
    work = []
    records = []
    for h, case in enumerate(cases):
        known = fixed_rows(case)
        for b, c, w in attachments(case):
            targets = counts_to_groups(case, known, (b, c))
            fail = fixed_pair_failure(known) or margins(known, targets)
            record = {"skeleton": h, "flags": [b, c], "weight": w}
            records.append(record)
            if fail:
                record.update(status="margin", certificate=fail)
            else:
                record.update(status="unknown")
                work.append((record, known, targets))
    print("Anchor and flag census", json.dumps({"skeletons": len(cases), "flag_representatives": len(records),
          "labelled_flags": sum(r["weight"] for r in records), "past_margins": len(work)}), flush=True)
    write_json(out / "cases.json", records)
    print("::orx:: " + json.dumps({"phase": "outer", "step": 0, "of": len(records)}), flush=True)
    for index, (rec, known, targets) in enumerate(work):
        if time.monotonic() >= deadline or free_bytes() < RESERVE:
            break
        def generate(x):
            return tuple(row_domain(x, known, targets))
        stage, trace, graph = complete(known, targets, generate, min(deadline, time.monotonic() + 1.5))
        if stage == "tree":
            cache = {}
            def checked(x):
                if x not in cache:
                    cache[x] = tuple(direct_domain(x, known, targets))
                return cache[x]
            try:
                replay(known, targets, trace, checked, deadline)
            except TimeoutError:
                break
            rec.update(status=stage, certificate=trace)
        elif graph is not None:
            write_json(out / "witness.json", witness_graph(known, graph))
            rec["status"] = stage
            break
        if index % 40 == 0:
            write_json(out / "cases.json", records)
    write_json(out / "cases.json", records)
    closed = {"margin", "tree"}
    totals = Counter(r["status"] for r in records)
    open_ids = sorted({r["skeleton"] for r in records if r["status"] not in closed})
    result = {"attachment_class": 5, "skeletons": len(cases), "closed_skeletons": len(cases) - len(open_ids),
              "open_skeleton_ids": open_ids, "representatives": len(records), "labelled_flag_placements": 25 * len(cases),
              "certified_placements": sum(r["weight"] for r in records if r["status"] in closed),
              "by_status": dict(totals), "replayed_nodes": sum(len(r["certificate"]) for r in records if r["status"] == "tree"),
              "cases_sha256": checksum(out / "cases.json"), "skeletons_sha256": checksum(out / "skeletons.json"),
              "all_excluded": not open_ids, "elapsed_seconds": round(time.monotonic() - start, 3)}
    write_json(out / "summary.json", result)
    print("111 triangle class 5", json.dumps(result), flush=True)
    print("::orx:: " + json.dumps({"phase": "outer", "step": len(records) - totals["unknown"], "of": len(records),
                                  "m": {k: result[k] for k in ("closed_skeletons", "certified_placements", "replayed_nodes")}}), flush=True)
    return result


def audit(out):
    cases = list(skeletons())
    summary = json.loads((out / "summary.json").read_bytes())
    for key in ("cases", "skeletons"):
        if checksum(out / (key + ".json")) != summary[key + "_sha256"]:
            raise ValueError("Directory hash mismatch")
    assert json.loads((out / "skeletons.json").read_bytes()) == [list(c) for c in cases]
    records = json.loads((out / "cases.json").read_bytes())
    expected = [(h, b, c, w) for h, case in enumerate(cases) for b, c, w in attachments(case)]
    assert [(r["skeleton"], *r["flags"], r["weight"]) for r in records] == expected
    checked = Counter()
    for r in records:
        case = cases[r["skeleton"]]
        known = fixed_rows(case)
        targets = counts_to_groups(case, known, r["flags"])
        if r["status"] == "margin":
            fail = fixed_pair_failure(known) or margins(known, targets)
            assert fail and list(fail) == r["certificate"]
        elif r["status"] == "tree":
            cached = {}
            def get(x):
                if x not in cached:
                    cached[x] = tuple(direct_domain(x, known, targets))
                return cached[x]
            replay(known, targets, r["certificate"], get)
        elif r["status"] not in ("unknown", "witness"):
            raise ValueError("Unknown record type")
        checked[r["status"]] += 1
    return dict(checked)


def run():
    print("Group double-count controls on 1024 graphs;", controls(), "normalized two-anchor skeletons", flush=True)
    out = Path.home() / ".local/share/openresearch/files/book-ramsey/three-low-triangle-five" / os.environ["ORX_RUN_ID"]
    explore(out)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--audit", type=Path, required=True)
    args = cli.parse_args()
    print(restrict(memory_mib=160, minimum_mib=80))
    print("Controls", controls(), "audit", audit(args.audit))
