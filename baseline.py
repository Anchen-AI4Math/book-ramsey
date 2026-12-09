"""Deterministic verifier controls followed by a K11,11 witness for B3 vs B10."""
import json
from itertools import combinations
from verifier import evaluate


def check(actual, expected):
    if actual != expected:
        raise RuntimeError(f"Expected {expected}, got {actual}")


def baseline():
    pairs = list(combinations(range(5), 2))
    for mask in range(1 << len(pairs)):
        edges = {pair for i, pair in enumerate(pairs) if mask & (1 << i)}
        # Independently enumerate monochromatic triples and tally their three spines.
        pages = dict.fromkeys(pairs, 0)
        for triple in combinations(range(5), 3):
            sides = list(combinations(triple, 2))
            if len({side in edges for side in sides}) == 1:
                for side in sides:
                    pages[side] += 1
        r = evaluate({"n": 5, "red_edges": edges}, 2, 3)
        excess = [max(0, count - (1 if edge in edges else 2)) for edge, count in pages.items()]
        check(r["violated_spines"], sum(x > 0 for x in excess))
        check(r["excess_pages"], sum(excess))
        for red, color in [(True, "red"), (False, "blue")]:
            check(r[color + "_max"], max((v for e, v in pages.items() if (e in edges) == red), default=0))
    witness = {"n": 22, "red_edges": [(u,v) for u in range(11) for v in range(11,22)]}
    result = evaluate(witness)
    check(result, dict(n=22, red_max=0, blue_max=9, violated_spines=0, excess_pages=0))
    for n, edges, expected in [(5, combinations(range(5), 2), 10), (12, [], 66)]:
        check(evaluate({"n": n, "red_edges": edges})["violated_spines"], expected)
    return result


if __name__ == "__main__":
    import os
    if "ORX_RUN_ID" in os.environ:
        from exact.local_driver import restrict
        from exact.triangle_seven_last import run
        print("Local resource limits", json.dumps(restrict(memory_mib=224, minimum_mib=100)), flush=True)
    print('::orx:: {"phase":"verify","step":0,"of":1}')
    result = baseline()
    print("1024 five-vertex colorings checked; K11,11 B3/B10:", json.dumps(result))
    print('::orx:: {"phase":"verify","step":1,"of":1,"m":{"witness_order":22,"violated_spines":0}}')
    if "ORX_RUN_ID" in os.environ:
        run()
