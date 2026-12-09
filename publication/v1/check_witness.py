"""Check the identity and page counts of the published 24-vertex witness."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import re
import sys


def decode_small_graph6(word):
    codes = [ord(char) - 63 for char in word]
    if not codes or any(x < 0 or x > 63 for x in codes) or codes[0] != 24:
        raise ValueError("expected a 24-vertex graph6 record")
    bits = "".join(f"{x:06b}" for x in codes[1:])
    if len(bits) != 276:
        raise ValueError("expected 276 edge bits")
    return {(u, v) for v in range(24) for u in range(v)
            if bits[v * (v - 1) // 2 + u] == "1"}


def inspect(n, edges):
    # Each monochromatic triple contributes one page to each of its three spines.
    pages = {pair: 0 for pair in combinations(range(n), 2)}
    for triple in combinations(range(n), 3):
        pairs = list(combinations(triple, 2))
        if len({edge in edges for edge in pairs}) == 1:
            for edge in pairs:
                pages[edge] += 1
    return [dict(sorted(Counter(p for e, p in pages.items()
                                if (e in edges) == red).items()))
            for red in (True, False)]


def main(root):
    data = json.loads((root / "seed24.json").read_text())
    n = data["n"]
    rows = data["red_edges"]
    if n != 24 or any(len(e) != 2 or any(type(x) is not int for x in e)
                      or not 0 <= e[0] < e[1] < n for e in rows):
        raise ValueError("invalid labelled edge list")
    edges = set(map(tuple, rows))
    if len(edges) != len(rows):
        raise ValueError("repeated red edge")
    word = re.search(r"^  data: '([^']+)'$", (root / "lower-25.yml").read_text(), re.M)
    if not word or decode_small_graph6(word[1]) != edges:
        raise ValueError("graph6 and edge list disagree")
    red, blue = inspect(n, edges)
    print(json.dumps(dict(n=n, red_edges=len(edges), red=red, blue=blue)))
    if max(red) >= 3 or max(blue) >= 10:
        raise ValueError("forbidden book")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else
         Path(__file__).resolve().parents[2] / "certificates")
