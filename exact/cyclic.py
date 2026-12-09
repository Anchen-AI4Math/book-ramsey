"""Direct triangle count used by the small-order control in exact.general."""
from itertools import combinations


def triangle_score(graph, red, blue):
    red_edges = {tuple(pair) for pair in graph["red_edges"]}
    counts = dict.fromkeys(combinations(range(graph["n"]), 2), 0)
    for x, y, z in combinations(range(graph["n"]), 3):
        sides = [(x, y), (x, z), (y, z)]
        if len({edge in red_edges for edge in sides}) == 1:
            for edge in sides:
                counts[edge] += 1
    extras = [max(0, v - (red if edge in red_edges else blue) + 1)
              for edge, v in counts.items()]
    return sum(value > 0 for value in extras), sum(extras)