"""Exact completion of the fixed double-attachment rows in the 111-edge triangle case 7."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from .cyclic import triangle_score, write_json
from .local_driver import RESERVE, free_bytes


GROUPS = [tuple(range(i, i + 4)) for i in (0, 4, 8)] + [tuple(range(12, 19))]
CORE = tuple(range(19, 25))
DOUBLE = (3, 5, 6)
PAIRS4 = tuple(combinations(range(4), 2))
SOURCE = Path(__file__).with_name("triangle-seven-catalogue.json")


def mask(vs):
    return sum(1 << v for v in vs)


def graph(case):
    adj = [0] * 25
    def add(u, v):
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    for a, b in combinations(range(19, 22), 2):
        add(a, b)
    for k, bits in enumerate(DOUBLE):
        for i in range(3):
            if bits >> i & 1:
                add(19 + i, 22 + k)
    for i, (group, rows) in enumerate(zip(GROUPS, [*case["single_groups"], case["empty_group"]], strict=True)):
        for x, bits in zip(group, rows, strict=True):
            if i < 3:
                add(x, 19 + i)
            for k in range(3):
                if bits >> k & 1:
                    add(x, 22 + k)
    assert [adj[u].bit_count() for u in CORE] == [8, 8, 8, 9, 9, 9]
    return adj


def degree(x):
    return 8 if 19 <= x < 22 else 9


def limit(u, v, red):
    return 2 if red else degree(u) + degree(v) - 14


def compositions(total):
    for row in product(range(total + 1), repeat=3):
        if sum(row) <= total:
            yield (*row, total - sum(row))


def preparation(adj):
    inside = []
    budgets = []
    upper = []
    allocations = []
    for i, group in enumerate(GROUPS[:3]):
        f = 19 + i
        upper.append([limit(f, x, adj[f] >> x & 1) - (adj[f] & adj[x]).bit_count() for x in range(19)])
        used = sum(limit(f, v, adj[f] >> v & 1) - (adj[f] & adj[v]).bit_count() for v in CORE if v != f)
        budgets.append(2 - used)
        if budgets[-1] < 0:
            return [], [], []
        graphs = {}
        for g in range(64):
            partial = adj.copy()
            for j, (a, b) in enumerate(PAIRS4):
                if g >> j & 1:
                    u, v = group[a], group[b]
                    partial[u] |= 1 << v
                    partial[v] |= 1 << u
            neighbors = [v for v in range(25) if adj[f] >> v & 1]
            deficits = [2 - (partial[x] & adj[f]).bit_count() for x in group]
            if min(deficits) < 0 or sum(deficits) > budgets[-1]:
                continue
            if any(all(partial[u] >> v & 1 for u, v in combinations(t, 2)) for t in combinations(neighbors, 3)):
                continue
            graphs.setdefault(sum(deficits), []).append(g)
        inside.append(graphs)
        allocations.append([p for p in compositions(budgets[-1]) if p[i] in graphs])
    sums = [[sum(row[x] for x in group) for group in GROUPS] for row in upper]
    tables = [t for t in product(*allocations)
              if all(sums[i][j] - t[i][j] == sums[j][i] - t[j][i] for i, j in combinations(range(3), 2))]
    if not tables:
        return [], [], []
    maximum = [[max(t[i][j] for t in tables) for j in range(4)] for i in range(3)]
    graphs = [sum(1 << g for r in {t[i][i] for t in tables} for g in inside[i][r]) for i in range(3)]
    return tables, maximum, graphs


def catalogue():
    source = SOURCE.read_bytes().replace(b"\r\n", b"\n")
    if sha256(source).hexdigest() != "63c0533e0d285ee9b7a334d9df3558dd01938fa5554f44ec5c6c105880150bc0":
        raise ValueError("The fixed-row catalogue differs from its reviewed input")
    data = json.loads(SOURCE.read_bytes())
    cases = data["classes"]
    assert len(cases) == 350 and sum(c["orbit_size"] for c in cases) == 1861
    return cases


def run():
    deadline = time.monotonic() + 180
    root = Path.home() / ".local/share/openresearch/files/book-ramsey"
    out = root / "three-low-triangle-seven" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(SOURCE, out / "catalogue.json")
    shutil.copyfile(Path(__file__).with_name("triangle-seven-coverage.md"), out / "coverage.md")
    cases = catalogue()
    records = [{"case": i, "weight": c["orbit_size"], "status": "unvisited"} for i, c in enumerate(cases)]
    pending = []
    print('::orx:: {"phase":"prepare","step":0,"of":350}', flush=True)
    for i, c in enumerate(cases):
        adj = graph(c)
        tables, maximum, graphs = preparation(adj)
        records[i]["tables"] = len(tables)
        if not tables:
            records[i]["status"] = "margin"
        else:
            pending.append((i, adj, maximum, graphs))
    print("Group margin census", len(pending), "surviving fixed designs of", len(cases), flush=True)
    print('::orx:: {"phase":"prepare","step":350,"of":350}', flush=True)
    write_json(out / "cases.json", records)
    print('::orx:: {"phase":"outer","step":0,"of":350}', flush=True)
    certified = 0
    nodes = 0
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        exe = work / ("outer.exe" if os.name == "nt" else "outer")
        compiler = shutil.which("g++") or shutil.which("clang++")
        subprocess.run([compiler, "-O2", "-std=c++17", str(Path(__file__).with_name("triangle_seven_rows.cpp")), "-o", str(exe)], check=True)
        for i, adj, maximum, graphs in pending:
            if free_bytes() < RESERVE:
                break
            payload = " ".join(map(str, [*adj, *sum(maximum, []), *graphs]))
            path = out / f"case-{i:03d}.tree"
            args = [str(exe), str(path), "1.4", "12000"]
            try:
                result = subprocess.check_output(args, input=payload, text=True, timeout=8).split()
            except subprocess.TimeoutExpired:
                records[i]["status"] = "unknown"
                write_json(out / "cases.json", records)
                if time.monotonic() >= deadline:
                    break
                continue
            status, n = result[0], int(result[1])
            if status == "tree":
                try:
                    check = subprocess.check_output([str(exe), str(path), "replay"], input=payload, text=True, timeout=15).split()
                except subprocess.TimeoutExpired:
                    records[i]["status"] = "unknown"
                    write_json(out / "cases.json", records)
                    if time.monotonic() >= deadline:
                        break
                    continue
                if check != ["replayed", str(n)]:
                    raise ValueError("The replay disagrees with the search")
                certified += 1
                nodes += n
                records[i].update(status="tree", nodes=n, tree_sha256=sha256(path.read_bytes()).hexdigest())
            elif status == "witness":
                from verifier import evaluate
                whole = [adj[x] | int(result[2 + x]) if x < 19 else adj[x] for x in range(25)]
                candidate = {"n": 25, "red_edges": [(x, y) for x, y in combinations(range(25), 2) if whole[x] >> y & 1]}
                assert all((whole[x] >> y & 1) == (whole[y] >> x & 1) for x,y in combinations(range(25),2))
                assert [t.bit_count() for t in whole] == [degree(x) for x in range(25)]
                assert len(candidate["red_edges"]) == 111 and evaluate(candidate, 3, 10)["violated_spines"] == 0
                assert triangle_score(candidate, 3, 10) == (0, 0)
                write_json(out / "witness.json", candidate)
                records[i]["status"] = status
                break
            elif status == "unknown":
                records[i].update(status="unknown", attempted_nodes=n)
            else:
                raise ValueError("Unexpected completion status")
            write_json(out / "cases.json", records)
            if deadline <= time.monotonic():
                break
    write_json(out / "cases.json", records)
    cnt = Counter(r["status"] for r in records)
    unresolved = [r["case"] for r in records if r["status"] not in ("margin", "tree", "witness")]
    summary = {"normalized": 350, "raw": 1861, "counts": dict(cnt), "excluded": cnt["margin"] + certified,
               "unresolved_ids": unresolved, "replayed_nodes": nodes,
               "covered_weight": sum(r["weight"] for r in records if r["status"] in ("margin", "tree")),
               "catalogue_sha256": sha256(SOURCE.read_bytes()).hexdigest(), "all_excluded": cnt["margin"] + certified == 350}
    write_json(out / "summary.json", summary)
    print("Triangle 7",json.dumps({k:v for k,v in summary.items() if k!="unresolved_ids"}), "unresolved",len(unresolved),flush=True)
    print("::orx:: " + json.dumps({"phase":"outer","step":350-len(unresolved),"of":350,"m":{
          "excluded":summary["excluded"],"unresolved":len(unresolved),"nodes":nodes}}),flush=True)


def audit(out):
    cases = catalogue()
    if cases != json.loads((out / "catalogue.json").read_bytes())["classes"]:
        raise ValueError("Archived catalogue differs")
    records = json.loads((out / "cases.json").read_bytes())
    n = total = weight = 0
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / ("outer.exe" if os.name == "nt" else "outer")
        compiler = shutil.which("g++") or shutil.which("clang++")
        subprocess.run([compiler, "-O2", "-std=c++17", str(Path(__file__).with_name("triangle_seven_rows.cpp")), "-o", str(exe)], check=True)
        for i, (c, record) in enumerate(zip(cases, records, strict=True)):
            assert (record["case"], record["weight"]) == (i, c["orbit_size"])
            adj = graph(c)
            tables, maximum, graphs = preparation(adj)
            assert record["tables"] == len(tables)
            if record["status"] == "margin":
                assert not tables
            elif record["status"] == "tree":
                assert tables
                tree = out / f"case-{i:03d}.tree"
                assert sha256(tree.read_bytes()).hexdigest() == record["tree_sha256"]
                inp = " ".join(map(str, [*adj, *sum(maximum, []), *graphs]))
                result = subprocess.check_output([str(exe), str(tree), "replay"], input=inp, text=True).split()
                assert result == ["replayed", str(record["nodes"])]
                total += record["nodes"]
            elif record["status"] in ("unknown", "unvisited", "witness"):
                continue
            else:
                raise ValueError("Unknown record")
            n += 1
            weight += record["weight"]
    s = json.loads((out / "summary.json").read_bytes())
    assert (n, total, weight) == (s["excluded"], s["replayed_nodes"], s["covered_weight"])
    return {"excluded": n, "nodes": total, "covered_weight": weight}


if __name__ == "__main__":
    import argparse
    from .local_driver import restrict
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--audit", required=True, type=Path)
    parsed = cli.parse_args()
    print(restrict(memory_mib=224, minimum_mib=100))
    print(audit(parsed.audit))
