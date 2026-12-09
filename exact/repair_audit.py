"""Independently validate every input clause of a fixed-label Hamming-ball exclusion."""

import argparse
import itertools
import json
from pathlib import Path

from .lrat import read_cnf, replay


def counter_rows(order, radius):
    """All listed clauses hold when the auxiliary bits have actual prefix counts."""
    edge_count = len(order)
    if radius == 0:
        return edge_count, [(-i,) for i in order]
    if radius >= edge_count:
        return edge_count, []
    count = edge_count
    prefixes = {}
    for i in range(1, edge_count):
        for j in range(1, min(i, radius) + 1):
            count += 1
            prefixes[i, j] = count
    rows = []
    for i in range(1, edge_count + 1):
        literal = order[i - 1]
        if i > radius:
            rows.append((-literal, -prefixes[i - 1, radius]))
        if i < edge_count:
            for j in range(1, min(i, radius) + 1):
                if i > j:
                    rows.append((-prefixes[i - 1, j], prefixes[i, j]))
                if j == 1:
                    rows.append((-literal, prefixes[i, j]))
                else:
                    rows.append((-literal, -prefixes[i - 1, j - 1], prefixes[i, j]))
    return count, rows


def audit(directory, proof=True):
    graph = json.loads((directory / "center.json").read_bytes())
    config = json.loads((directory / "books.json").read_bytes())
    n, radius = graph["n"], config["radius"]
    if n < 1 or radius < 0 or min(config["red"], config["blue"]) < 1:
        raise ValueError("Invalid case metadata")
    edges = list(itertools.combinations(range(n), 2))
    red_edges = {tuple(sorted(e)) for e in graph["red_edges"]}
    if len(red_edges) != len(graph["red_edges"]) or not red_edges.issubset(edges):
        raise ValueError("Invalid center graph")
    index = {e: i for i, e in enumerate(edges, 1)}
    variables, rows = read_cnf(directory / "general.cnf")
    order = config.get("counter_order", list(range(1, len(edges) + 1)))
    if sorted(order) != list(range(1, len(edges) + 1)):
        raise ValueError("Counter inputs must enumerate every edge exactly once")
    count, expected = counter_rows(order, radius)
    if variables != count or rows[1:len(expected) + 1] != expected:
        raise ValueError("The CNF differs from the declared Hamming constraint")
    book_rows = rows[1 + len(expected):]
    if len(book_rows) != len(config["books"]):
        raise ValueError("Clause provenance count differs")
    for clause, book in zip(book_rows, config["books"]):
        color, u, v, *pages = book
        threshold = config["red"] if color == 1 else config["blue"]
        if (color not in (0, 1) or not 0 <= u < v < n or len(pages) != threshold or
                len({u, v, *pages}) != threshold + 2 or any(not 0 <= w < n for w in pages)):
            raise ValueError("Invalid spine or page set")
        needed = {(u, v)}
        for w in pages:
            needed.update([tuple(sorted((u, w))), tuple(sorted((v, w)))])
        # If the center edge already has the book color, a positive flip destroys it.
        intended = {index[e] if (e in red_edges) == bool(color) else -index[e] for e in needed}
        if len(clause) != len(intended) or set(clause) != intended:
            raise ValueError("A CNF clause does not forbid its specified monochromatic book")
    result = {"edge_bits": len(edges), "radius": radius, "checked_book_clauses": len(book_rows)}
    if proof:
        result.update(replay(directory / "general.cnf", directory / "trace.lrat"))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    print("VERIFIED LOCAL EXCLUSION", audit(args.directory))
