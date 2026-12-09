"""Check equality of full and shortened lexicographic comparisons on root-fixed edge words."""

import gzip
import json
from collections import Counter
from hashlib import file_digest, sha256
from itertools import combinations, islice
from pathlib import Path

from exact.local_driver import check_pressure, restrict


ROOT = Path.home() / ".local/share/openresearch/files/book-ramsey/theory-certificates"
SOURCE = ROOT / "degree-ten-semantic-decoder/8e465f8e-c962-4f28-b341-57077eada440"
TARGET = ROOT / "lean-lex-preservation/9e9a8dd5-282f-459f-a434-189dc11d4b11"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_action(action, short, edges, ids, fixed):
    move = list(range(25))
    if action[0] == "outside_swap":
        _, u, v = action
        move[u], move[v] = v, u
    else:
        require(action[0] == "root_stabilizer", "Unrecognized permutation")
        _, swap, shift, sign = action
        move[1:3] = (2, 1) if swap else (1, 2)
        move[3:11] = [3 + (sign*j + shift) % 8 for j in range(8)]
    require(sorted(move) == list(range(25)), "Invalid permutation")
    full = [(ids[u, v], ids[tuple(sorted((move[u], move[v])))]) for u, v in edges]
    require(all(fixed.get(a) == fixed.get(b) for a, b in full), "Does not preserve root units")
    kept = set(short)
    require(short == [p for p in full if p in kept], "Compressed list is not an ordered subsequence")
    parent = list(range(302))

    def find(v):
        while v != parent[v]:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for edge, red in fixed.items():
        parent[edge] = 301 if red else 0
    counts = Counter()
    for a, b in full:
        if (a, b) in kept:
            counts["retained"] += 1
            parent[find(a)] = find(b)
        else:
            require(find(a) == find(b), f"First mismatch may be lost at {(a,b)} for {action}")
            reason = "same_edge" if a == b else "root_units" if a in fixed else "earlier_ties"
            counts[reason] += 1
    require(find(0) != find(301), "Comparison prefix contradicts the fixed bits")
    negative = None
    if action[0] == "outside_swap":
        a, b = short[0]
        require(a not in fixed and b not in fixed, "Expected a free first comparison")
        assignment = {e for e, red in fixed.items() if red} | {b}

        def sign_of(pairs):
            return next((1 if x in assignment else -1 for x, y in pairs
                         if (x in assignment) != (y in assignment)), 0)

        require((sign_of(full), sign_of(short), sign_of(short[1:])) == (-1,-1,0),
                "Single-comparison deletion did not expose a lex failure")
        negative = {"deleted_pair":[a,b], "only_red_free_edge":b, "sign_full":-1, "sign_after_deletion":0}
    return {"action":action, "counts":dict(counts), "deletion_control":negative}


def run():
    caps = restrict(160, 105)
    catalogue = json.loads((SOURCE / "report.json").read_bytes())["cases"]
    edges = list(combinations(range(25), 2))
    ids = {pair:i for i,pair in enumerate(edges,1)}
    common = None
    for case in catalogue:
        check_pressure()
        raw = (SOURCE / case["decoder_file"]).read_bytes()
        require(sha256(raw).hexdigest() == case["decoder_sha256"], "Decoder digest changed")
        decoded = json.loads(gzip.decompress(raw))
        require([["edge",u,v] for u,v in edges] == decoded["atoms"][1:301], "Wrong edge numbering")
        fixed, actions, unit_rows = {}, [], []
        for block in decoded["blocks"]:
            if block["kind"] == "unit" and block["role"][0] == "fixed_root_neighbourhood":
                lit = block["literal"]
                require(ids[tuple(block["role"][1:])] == abs(lit), "Root unit names a different edge")
                fixed[abs(lit)] = lit > 0
                unit_rows.append((block["first_clause"],lit))
            if block["kind"] == "lex":
                actions.append((block["action"],list(map(tuple,block["pairs"]))))
        del decoded
        lo, hi = case["range"]
        cnf = ROOT / "all-ten-pages" / case["source_run"] / f"count-{lo:02d}-{hi:02d}" / "formula.cnf"
        with cnf.open("rb") as stream:
            require(file_digest(stream,"sha256").hexdigest() == case["cnf_sha256"], "CNF digest changed")
            stream.seek(0)
            stream.readline()
            lines = islice(stream,148600,148669)
            actual = [(k,int(line.split()[0])) for k,line in enumerate(lines,148601)
                      if len(line.split()) == 2 and line.split()[1] == b"0"]
        require(actual == unit_rows and len(actual) == 69, "Fixed literals differ from the raw DIMACS")
        if common is None:
            common = fixed, actions
        require(common == (fixed, actions), "The six cases differ")
    require(len(catalogue) == 6 and len(fixed) == 69 and len({tuple(a) for a,_ in actions}) == 123,
            "Incomplete archive")
    rows = [check_action(a,s,edges,ids,fixed) for a,s in actions]
    totals = sum((Counter(row["counts"]) for row in rows), Counter())
    controls = sum(row["deletion_control"] is not None for row in rows)
    require(sum(totals.values()) == 36900 and totals["retained"] == 5586 and controls == 91,
            "Unexpected audit size")
    out = TARGET / "xenon-lex-closure.json"
    out.write_text(json.dumps({"resources":caps, "matched_archives":len(catalogue), "fixed_units":len(fixed),
        "totals":dict(totals), "single_deletions":controls, "actions":rows}, indent=2)+"\n",encoding="utf8")
    print(dict(totals), "deletions", controls, "SHA256", sha256(out.read_bytes()).hexdigest())


if __name__ == "__main__":
    run()
