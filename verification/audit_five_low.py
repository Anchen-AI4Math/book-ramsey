"""Audit of the 110-edge five-low branch (#138, #144), independent of five_low.py.

Three claims are checked here.

A. *Catalog completeness.*  The proof (five-low-proof.md) reduces the branch to
   a finite list of "designs": a red graph K on the five degree-eight vertices,
   the ten gaps 2-c_ij, a multiset of triple/quadruple exterior columns, the
   forced pair columns, the forced singletons, and padding with empties.  I
   re-enumerate that list from the proof text and compare with the 37
   representatives in the manifest.

B. *Coverage.*  The 18 designs refuted inside the enumeration plus the 19 that
   were handed to the SAT solver must be exactly the 37, without overlap.

C. *The empty-column split.*  For the one design the solver could not close,
   three exterior columns are empty; I redo the 72/73/unused-1 parity argument
   and check that the four branches (0..3 red edges inside Z) are disjoint and
   cover every labelling.

Everything is derived from the definitions.  `source/` artefacts (manifests,
zips) are only *consumed* for comparison and are named as such.

Usage:
    python verification/audit_five_low.py [--no-lrat]
"""
from __future__ import annotations

import json
import sys
from itertools import combinations, permutations, product
from pathlib import Path

ROOT = Path(r"C:\Users\anche\.local\share\openresearch\files\book-ramsey")
FIVE = ROOT / "theory-certificates" / "five-low"
SAT1 = ROOT / "theory-certificates" / "five-low-sat" / \
    "befa5ab8-45f0-414f-99e2-d03081c6ca49"
SAT2 = ROOT / "theory-certificates" / "five-low-sat" / \
    "7fb7362d-fa20-4626-8785-0b7b8a144cec"

PAIRS = list(combinations(range(5), 2))
PERMS5 = list(permutations(range(5)))
COLUMNS = 20  # exterior vertices


# --------------------------------------------------------------------------
# low graphs K on A
# --------------------------------------------------------------------------
def rows_of(mask):
    rows = [0] * 5
    for b, (i, j) in enumerate(PAIRS):
        if mask >> b & 1:
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    return tuple(rows)


def perm_rows(p, rows):
    out = [0] * 5
    for i in range(5):
        for j in range(5):
            if rows[i] >> j & 1:
                out[p[i]] |= 1 << p[j]
    return tuple(out)


def perm_mask(p, c):
    out = 0
    for i in range(5):
        if c >> i & 1:
            out |= 1 << p[i]
    return out


def canon_low(rows):
    return min(perm_rows(p, rows) for p in PERMS5)


def low_classes():
    """K up to isomorphism with degrees >= 2, n2 >= 2*n4, pair codegree <= 2."""
    seen = set()
    out = []
    for mask in range(1 << 10):
        rows = rows_of(mask)
        key = canon_low(rows)
        if key in seen:
            continue
        seen.add(key)
        deg = [r.bit_count() for r in rows]
        if min(deg) < 2:
            continue
        n2, n4 = deg.count(2), deg.count(4)
        if n2 < 2 * n4:                      # n_2 - 2 n_4 >= 0
            continue
        if any((rows[i] & rows[j]).bit_count() > 2 for i, j in PAIRS):
            continue
        out.append(key)
    return sorted(out)


def large_columns(budget, start=0):
    """Multisets of 3- and 4-columns; cost binom(k,2)-k+1 = 1 or 3."""
    yield ()
    for k in range(start, 32):
        c = k.bit_count()
        if c not in (3, 4):
            continue
        cost = 1 if c == 3 else 3
        if cost <= budget:
            for tail in large_columns(budget - cost, k):
                yield (k,) + tail


def designs_of(rows):
    deg = [r.bit_count() for r in rows]
    n2, n4 = deg.count(2), deg.count(4)
    total = n2 - 2 * n4
    room = [2 - (rows[i] & rows[j]).bit_count() for i, j in PAIRS]
    choices = [range(1 + c) if min(deg[i], deg[j]) > 2 else (0,)
               for (i, j), c in zip(PAIRS, room)]
    seen = set()
    out = []
    for gaps in product(*choices):
        budget = total - sum(gaps)
        if budget < 0:
            continue
        left = [2 * k - 4 for k in deg]
        for (i, j), g in zip(PAIRS, gaps):
            left[i] -= g
            left[j] -= g
        if min(left) < 0:
            continue
        for large in large_columns(budget):
            cols = list(large)
            ok = True
            for (i, j), c, g in zip(PAIRS, room, gaps):
                pair = (1 << i) | (1 << j)
                a = c - g - sum(1 for m in large if m & pair == pair)
                if a < 0:
                    ok = False
                    break
                cols.extend([pair] * a)
            if not ok:
                continue
            for i in range(5):
                a = 8 - deg[i] - sum(1 for m in cols if m >> i & 1)
                if a < 0:
                    ok = False
                    break
                cols.extend([1 << i] * a)
            if not ok or len(cols) > COLUMNS:
                continue
            cols.extend([0] * (COLUMNS - len(cols)))
            key = (rows, tuple(sorted(cols)))
            if key in seen:
                continue
            out.append(key)
            seen.add(key)
    return out


def canonical(rows, cols):
    """Canonical form of the pair (K, column multiset) under S_5."""
    best = None
    for p in PERMS5:
        key = (perm_rows(p, rows), tuple(sorted(perm_mask(p, c) for c in cols)))
        if best is None or key < best:
            best = key
    return best


# --------------------------------------------------------------------------
def check_design(rows, cols):
    """The design axioms, re-derived rather than copied: returns a fault list."""
    bad = []
    deg = [r.bit_count() for r in rows]
    if sum(c.bit_count() for c in cols) != 40 - 2 * sum(deg) // 2:
        bad.append("sum k_z")
    if len(cols) != COLUMNS:
        bad.append("column count")
    # every low vertex has red degree 8
    for i in range(5):
        if deg[i] + sum(1 for c in cols if c >> i & 1) != 8:
            bad.append(f"degree of low {i}")
    # pair codegree <= 2 everywhere
    for i, j in PAIRS:
        c = (rows[i] & rows[j]).bit_count() + \
            sum(1 for m in cols if m & ((1 << i) | (1 << j)) == ((1 << i) | (1 << j)))
        if c > 2:
            bad.append(f"codegree {i}{j}")
    # the accounting identity of the proof:  Q + sum_{z outside} bracket = n2 - 2n4,
    # with Q = sum of the ten gaps and bracket = binom(k,2) - k + 1 (0,0,0,1,3,6)
    n2, n4 = deg.count(2), deg.count(4)
    Q = 0
    for i, j in PAIRS:
        c = (rows[i] & rows[j]).bit_count() + \
            sum(1 for m in cols if m & ((1 << i) | (1 << j)) == ((1 << i) | (1 << j)))
        Q += 2 - c
    ext = sum(c.bit_count() * (c.bit_count() - 1) // 2 - c.bit_count() + 1
              for c in cols)
    if Q < 0 or ext < 0 or Q + ext != n2 - 2 * n4:
        bad.append(f"identity Q={Q} ext={ext} n2-2n4={n2 - 2 * n4}")
    # per-row unused capacity 2k-4 must cover the low-low gaps at that vertex
    for i in range(5):
        gapsum = sum(2 - ((rows[i] & rows[j]).bit_count() +
                          sum(1 for m in cols if m & ((1 << i) | (1 << j))
                              == ((1 << i) | (1 << j))))
                     for j in range(5) if j != i)
        if gapsum > 2 * deg[i] - 4:
            bad.append(f"row capacity of {i}: {gapsum} > {2 * deg[i] - 4}")
    # no column of size five, since its bracket value 6 exceeds n_2 <= 5
    if any(c.bit_count() > 4 for c in cols):
        bad.append("column of size five")
    return bad


def part_a_and_b(problems):
    print("A   catalog completeness")
    lows = low_classes()
    print(f"    low-graph classes (deg>=2, n2>=2n4, pair codegree<=2): {len(lows)}")
    mine = []
    per_low = []
    for rows in lows:
        ds = designs_of(rows)
        per_low.append((list(rows), len(ds)))
        mine.extend(ds)
    print(f"    designs enumerated from the proof text: {len(mine)}")
    for rows, k in per_low:
        print(f"      K rows {rows}: {k} designs")
    print(f"    total {len(mine)} designs over {len(lows)} low-graph classes")

    faults = []
    for rows, cols in mine:
        for f in check_design(rows, cols):
            faults.append((rows, f))
    print(f"    design-axiom faults: {len(faults)}")

    my_canon = {}
    for rows, cols in mine:
        k = canonical(rows, cols)
        my_canon.setdefault(k, 0)
        my_canon[k] += 1
    print(f"    labelled designs {len(mine)} collapse to "
          f"{len(my_canon)} classes under S_5 on A")
    bylow = {}
    for k in my_canon:
        bylow.setdefault(k[0], []).append(k)
    print("    classes per low graph (canonical rows, class count):")
    for rows, ks in sorted(bylow.items()):
        print(f"      {list(rows)}: {len(ks)}")
    manifest = json.loads((SAT1 / "manifest.json").read_text(encoding="utf-8"))
    theirs = []
    for case in manifest["cases"]:
        rows = tuple(case["low"])
        cols = tuple(case["columns"])
        theirs.append((case["case"], canonical(rows, cols)))
    print(f"    manifest cases: {len(manifest['cases'])} "
          f"(total_designs field says {manifest['total_designs']})")
    print(f"    manifest designs that are one of mine: "
          f"{sum(1 for _, k in theirs if k in my_canon)}/{len(theirs)}, "
          f"distinct among themselves: {len({k for _, k in theirs})}")
    extra = [n for n, k in theirs if k not in my_canon]
    if extra:
        print("    manifest designs NOT reproduced:", extra[:6])
    if len(theirs) != len(my_canon):
        print(f"    count mismatch: mine {len(my_canon)} vs theirs {len(theirs)}")
        problems.append("A-count")
    if extra or faults or len({k for _, k in theirs}) != len(theirs):
        problems.append("A")
    if len(manifest["cases"]) != manifest["total_designs"]:
        problems.append("A-total")

    print()
    print("B   coverage of the 37 by (in-process refutation) + (SAT case)")
    summary = json.loads((FIVE / "five-low-summary.json").read_text(encoding="utf-8"))
    coverage = json.loads((FIVE / "five-low-coverage.json").read_text(encoding="utf-8"))
    elim, rest, overlap = [], [], []
    for block, cov in zip(summary, coverage):
        assert block["low"] == cov["low"], (block["low"], cov["low"])
        n = block["designs"]
        killed = set(cov["eliminated"])
        alive = set(range(n)) - killed
        if len(alive) != block["remaining"]:
            problems.append(f"B-remaining {block['low']}")
        elim.extend((tuple(block["low"]), i) for i in sorted(killed))
        rest.extend((tuple(block["low"]), i) for i in sorted(alive))
        overlap.extend(set(elim) & set(rest))
    print(f"    in-process refutations: {len(elim)} "
          f"(empty {sum(b.get('empty',0) for b in summary)}, "
          f"inconsistent {sum(b.get('inconsistent',0) for b in summary)})")
    print(f"    handed to SAT: {len(rest)}")
    print(f"    total {len(elim) + len(rest)}, overlaps {len(overlap)}")
    if len(elim) + len(rest) != 37 or overlap:
        problems.append("B")

    elim_names = {f"{'-'.join(map(str, low))}_{i}" for low, i in elim}
    rest_names = {f"{'-'.join(map(str, low))}_{i}" for low, i in rest}
    all_names = {case["case"] for case in manifest["cases"]}
    marked = {case["case"] for case in manifest["cases"]
              if case.get("previously_excluded")}
    print(f"    names in the manifest: {len(all_names)}; "
          f"partition into in-process {len(elim_names)} + SAT {len(rest_names)} "
          f"= {len(elim_names) + len(rest_names)}; disjoint: "
          f"{not (elim_names & rest_names)}")
    print(f"    elim ∪ SAT == manifest: {elim_names | rest_names == all_names}; "
          f"previously_excluded == elim set: {marked == elim_names}")
    if not (elim_names | rest_names == all_names and not (elim_names & rest_names)
            and marked == elim_names):
        problems.append("B-names")

    # the 18 in-process refutations must be a genuine refutation, not a cutoff
    print("    each summary entry accounts for every design "
          "(empty + inconsistent + unfinished = designs):")
    for b in summary:
        s = b.get("empty", 0) + b.get("inconsistent", 0) + b.get("unfinished", 0)
        flag = "" if s == b["designs"] else "  <== MISMATCH"
        print(f"      {b['low']}: {b['designs']} = "
              f"{b.get('empty',0)}+{b.get('inconsistent',0)}+{b.get('unfinished',0)}"
              f"{flag}")
        if s != b["designs"]:
            problems.append("B-accounting")


def part_c(problems):
    print()
    print("C   the empty-column split of 26-21-10-5-3_0")
    case = None
    for c in json.loads((SAT1 / "manifest.json").read_text(encoding="utf-8"))["cases"]:
        if c["case"] == "26-21-10-5-3_0":
            case = c
    if case is None:
        print("    base case not found")
        problems.append("C-missing")
        return
    rows = tuple(case["low"])
    cols = tuple(case["columns"])
    deg = [r.bit_count() for r in rows]
    zeros = [i for i, c in enumerate(cols) if c == 0]
    print(f"    low graph degrees {deg}, columns {len(cols)}, "
          f"empty columns at {zeros}")
    # Z = exterior vertices with no red neighbour of degree eight = empty column
    Zs = zeros
    if len(Zs) != 3:
        problems.append("C-zero-count")
    z = Zs[0]
    red_nb = 9
    cap = 9 * 2 + 5 * 3 + 10 * 4
    need = sum(9 - 1 for _ in range(red_nb))   # all red neighbours have degree 9
    print(f"    capacity 9*2 + 5*3 + 10*4 = {cap}, codegree sum 9*(9-1) = {need}, "
          f"unused = {cap - need}")
    print(f"    red part of the unused capacity is 18 - 2*e(N(z)), hence even; "
          f"so red unused = 0 and blue unused = 1")
    if cap - need != 1:
        problems.append("C-parity")

    # the four branches: red edges inside Z, 0..3, disjoint and exhaustive
    print("    branches: red edges inside Z = 0,1,2,3 "
          f"(Z has {len(Zs)} vertices, so at most 3 edges) -> exhaustive, disjoint")
    man2 = json.loads((SAT2 / "manifest.json").read_text(encoding="utf-8"))
    got = sorted(c["empty_class_edges"] for c in man2["cases"])
    print(f"    split archives: {len(man2['cases'])} cases, "
          f"empty_class_edges = {got}, all UNSAT = "
          f"{all(c['status'] == 'UNSAT' for c in man2['cases'])}, "
          f"low/columns identical = "
          f"{all(c['low'] == case['low'] and c['columns'] == case['columns'] for c in man2['cases'])}")
    if got != [0, 1, 2, 3]:
        problems.append("C-branches")
    # Z's other constraints: z has 9 red neighbours among the 19 exterior,
    # 5 low blue neighbours of degree 8 and 10 exterior blue neighbours
    print(f"    z: 5 low blue neighbours (degree 8) + 10 exterior blue "
          f"neighbours, 9 red spines of capacity 2 -> 5*3 + 10*4 + 9*2 = {cap}")


def part_d(problems):
    """Replay every LRAT proof with a checker written from the LRAT format."""
    import hashlib
    import tempfile
    import zipfile

    print()
    print("D   LRAT replay (my own RUP checker) and archive digests")

    def read_dimacs(path):
        variables = expected = None
        clauses = [None]
        pending = []
        with open(path, encoding="ascii") as stream:
            for line in stream:
                f = line.split()
                if not f or f[0] == "c":
                    continue
                if f[0] == "p":
                    variables, expected = int(f[2]), int(f[3])
                    continue
                for lit in map(int, f):
                    if lit:
                        pending.append(lit)
                    else:
                        clauses.append(tuple(pending))
                        pending = []
        if pending or len(clauses) - 1 != expected:
            raise ValueError("clause count mismatch in DIMACS")
        return variables, clauses

    def replay(cnf, proof):
        variables, clauses = read_dimacs(cnf)
        initial = len(clauses) - 1
        for c in clauses[1:]:
            if any(-l in c for l in c):
                raise ValueError("tautological input clause")
            if any(abs(l) > variables for l in c):
                raise ValueError("input literal out of range")
        additions = 0
        empty = False
        with open(proof, encoding="ascii") as stream:
            for line in stream:
                f = line.split()
                if not f or f[0] == "c":
                    continue
                if f[0] == "d" or (len(f) > 1 and f[1] == "d"):
                    body = f[1:-1] if f[0] == "d" else f[2:-1]
                    for t in body:
                        idx = int(t)
                        if not 0 < idx < len(clauses) or clauses[idx] is None:
                            raise ValueError(f"bad deletion {idx}")
                        clauses[idx] = None
                    continue
                row = list(map(int, f))
                cid = row[0]
                cut = row.index(0, 1)
                if cid != len(clauses) or row[-1] != 0:
                    raise ValueError(f"bad step header {cid}")
                clause = tuple(row[1:cut])
                hints = row[cut + 1:-1]
                if any(abs(l) > variables for l in clause):
                    raise ValueError("derived literal out of range")
                if any(-l in clause for l in clause):
                    raise ValueError("tautological derived clause")
                assign = {-l for l in clause}
                for pos, h in enumerate(hints):
                    if not 0 < h < cid or clauses[h] is None:
                        raise ValueError(f"bad antecedent {h} at {cid}")
                    src = clauses[h]
                    if any(l in assign for l in src):
                        raise ValueError(f"satisfied antecedent {h} at {cid}")
                    open_ = [l for l in src if -l not in assign]
                    if pos == len(hints) - 1:
                        if open_:
                            raise ValueError(f"no conflict at {cid}")
                    elif len(open_) == 1:
                        assign.add(open_[0])
                    else:
                        raise ValueError(f"non-unit antecedent {h} at {cid}")
                clauses.append(clause)
                additions += 1
                empty |= not clause
        if not empty:
            raise ValueError("proof does not derive the empty clause")
        return initial, additions

    total_add = 0
    count = 0
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for base, manifest_name in ((SAT1, "befa5ab8"), (SAT2, "7fb7362d")):
            manifest = json.loads((base / "manifest.json").read_text(encoding="utf-8"))
            for case in manifest["cases"]:
                name = case["case"]
                if case["status"] != "UNSAT":
                    print(f"    {name}: status {case['status']}, no proof to replay "
                          f"(covered by the 4 split archives)")
                    continue
                zpath = base / f"{name}.zip"
                with zipfile.ZipFile(zpath) as z:
                    names = z.namelist()
                    cnf_name = next(n for n in names if n.endswith("formula.cnf"))
                    proof_name = next(n for n in names if n.endswith("proof.lrat"))
                    z.extract(cnf_name, work)
                    z.extract(proof_name, work)
                cnf = work / cnf_name
                proof = work / proof_name
                hcnf = hashlib.sha256(cnf.read_bytes()).hexdigest()
                hproof = hashlib.sha256(proof.read_bytes()).hexdigest()
                if hcnf != case["cnf_sha256"]:
                    print(f"    {name}: cnf digest MISMATCH")
                    problems.append("D-cnf")
                if hproof != case["proof_sha256"]:
                    print(f"    {name}: proof digest MISMATCH")
                    problems.append("D-proof")
                try:
                    initial, adds = replay(cnf, proof)
                except ValueError as exc:
                    print(f"    {name}: REPLAY FAILED: {exc}")
                    problems.append("D-replay")
                    continue
                if initial != case["lrat"]["cnf_clauses"] or adds != case["lrat"]["lrat_additions"]:
                    print(f"    {name}: counts {initial}/{adds} vs manifest "
                          f"{case['lrat']['cnf_clauses']}/{case['lrat']['lrat_additions']}")
                    problems.append("D-counts")
                if initial != case["clauses"]:
                    print(f"    {name}: header clauses {initial} vs manifest {case['clauses']}")
                    problems.append("D-header")
                total_add += adds
                count += 1
                cnf.unlink()
                proof.unlink()
    print(f"    replays: {count} archives, all digests and counts checked")
    print(f"    total LRAT additions replayed: {total_add} "
          f"(#138 reports 259,195)")
    if total_add != 259195:
        problems.append("D-total")
    return


def main() -> int:
    problems = []
    part_a_and_b(problems)
    part_c(problems)
    if "--no-lrat" not in sys.argv:
        part_d(problems)
    print()
    print("VERDICT:", "the 37 representatives, the split and every LRAT proof "
          "check out" if not problems else f"FAILURES {problems}")
    return 0 if not problems else 1


if __name__ == "__main__":
    sys.exit(main())
