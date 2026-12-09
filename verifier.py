"""Check a JSON graph {"n": N, "red_edges": [[0,1], ...]}; omitted edges are blue."""
import argparse
import json
from itertools import combinations
from pathlib import Path


def evaluate(graph, red_limit=3, blue_limit=10):
    n = graph["n"]
    if type(n) is not int or n < 1 or min(red_limit, blue_limit) < 1:
        raise ValueError("Expected positive order and book sizes")
    neighbors = [set() for _ in range(n)]
    for u, v in graph["red_edges"]:
        if type(u) is not int or type(v) is not int or not (0 <= u < n and 0 <= v < n):
            raise ValueError("Invalid vertex")
        if u == v or v in neighbors[u]:
            raise ValueError("Loop or repeated edge")
        neighbors[u].add(v)
        neighbors[v].add(u)
    result = {"n": n, "red_max": 0, "blue_max": 0, "violated_spines": 0, "excess_pages": 0}
    for u, v in combinations(range(n), 2):
        if v in neighbors[u]:
            color, limit = "red", red_limit
            pages = len(neighbors[u] & neighbors[v])
        else:
            color, limit = "blue", blue_limit
            pages = n - 2 - len(neighbors[u] | neighbors[v])
        key = color + "_max"
        result[key] = max(result[key], pages)
        result["violated_spines"] += pages >= limit
        result["excess_pages"] += max(0, pages - limit + 1)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path)
    parser.add_argument("--red", type=int, default=3)
    parser.add_argument("--blue", type=int, default=10)
    args = parser.parse_args()
    result = evaluate(json.loads(args.graph.read_text(encoding="utf-8")), args.red, args.blue)
    print(json.dumps(result))
    raise SystemExit(int(result["violated_spines"] > 0))
