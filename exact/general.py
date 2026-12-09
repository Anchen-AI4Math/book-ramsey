"""Generate a CNF for general book-Ramsey colorings, with no automorphism assumption."""

import argparse
import itertools
from pathlib import Path

from .page_cnf import Formula


def at_most(formula, literals, cap):
    """Forward sequential counter. An active (cap+1)-st input contradicts the bound."""
    if cap >= len(literals):
        return
    if cap == 0:
        for literal in literals:
            formula.clause(-literal)
        return
    previous = {}
    for i, literal in enumerate(literals, 1):
        if cap in previous:
            formula.clause(-literal, -previous[cap])
        if i == len(literals):
            break
        current = {j: formula.variable() for j in range(1, min(i, cap) + 1)}
        for j, value in current.items():
            if j in previous:
                formula.clause(-previous[j], value)
            if j == 1:
                formula.clause(-literal, value)
            else:
                formula.clause(-literal, -previous[j - 1], value)
        previous = current


def lex_ge(formula, pairs):
    """The first differing pair must be (red, blue). Equal prefixes propagate."""
    prefix = None
    for i, (left, right) in enumerate(pairs):
        guard = () if prefix is None else (-prefix,)
        formula.clause(*guard, left, -right)
        if i + 1 < len(pairs):
            prefix = formula.variable()
            formula.clause(*guard, -left, -right, prefix)
            formula.clause(*guard, left, right, prefix)


def edge_id(ids, u, v):
    return ids[min(u, v), max(u, v)]


def instance(n, red, blue, lex=True, degree_cut=True, *, red_page_literals=None):
    if n < 1 or min(red, blue) < 1:
        raise ValueError("Order and book sizes must be positive")
    edges = list(itertools.combinations(range(n), 2))
    ids = {edge: i for i, edge in enumerate(edges, 1)}
    formula = Formula(len(edges))
    red_triangles = [[] for _ in range(len(edges) + 1)]
    blue_triangles = [[] for _ in range(len(edges) + 1)]
    for x, y, z in itertools.combinations(range(n), 3):
        sides = [ids[x, y], ids[x, z], ids[y, z]]
        for sign, incident in [(1, red_triangles), (-1, blue_triangles)]:
            triangle = formula.variable()
            formula.clause(*[-sign * edge for edge in sides], triangle)
            for edge in sides:
                formula.clause(-triangle, sign * edge)
                incident[edge].append(triangle)
    for edge in range(1, len(edges) + 1):
        if red_page_literals is not None:
            red_page_literals[edges[edge - 1]] = red_triangles[edge]
        at_most(formula, red_triangles[edge], red - 1)
        at_most(formula, blue_triangles[edge], blue - 1)
    if degree_cut and n >= 23 and (red, blue) == (3, 10):
        for u in range(n):
            at_most(formula, [edge_id(ids, u, v) for v in range(n) if v != u], 12)
    if lex:
        for u, v in edges:
            pairs = [(edge_id(ids, u, w), edge_id(ids, v, w))
                     for w in range(n) if w not in (u, v)]
            lex_ge(formula, pairs)
    return formula, edges


def complete_fixed_edges(formula, edges, mask):
    """Small-control check: propagate the fixed edges, then set unforced bits false."""
    assignment = {i + 1 if mask & (1 << i) else -(i + 1) for i in range(len(edges))}
    while True:
        before = len(assignment)
        for clause in formula.clauses:
            if any(lit in assignment for lit in clause):
                continue
            open_literals = [lit for lit in clause if -lit not in assignment]
            if not open_literals:
                return False
            if len(open_literals) == 1:
                assignment.add(open_literals[0])
        if len(assignment) == before:
            break
    for i in range(1, formula.variables + 1):
        if i not in assignment:
            assignment.add(-i)
    if not all(any(lit in assignment for lit in clause) for clause in formula.clauses):
        raise ValueError("Small-order auxiliary assignment did not satisfy its formula")
    return True


def controls():
    from .cyclic import triangle_score
    n, red, blue = 5, 2, 3
    plain, edges = instance(n, red, blue, lex=False)
    normalized, _ = instance(n, red, blue, lex=True)
    seen = set()
    classes = 0
    for mask in range(1 << len(edges)):
        graph = {"n": n, "red_edges": [e for i, e in enumerate(edges) if mask & (1 << i)]}
        valid = triangle_score(graph, red, blue) == (0, 0)
        if complete_fixed_edges(plain, edges, mask) != valid:
            raise ValueError(f"Small-order encoding failure at mask {mask}")
        if mask not in seen:
            orbit = set()
            for perm in itertools.permutations(range(n)):
                relabel = {tuple(sorted((perm[u], perm[v]))) for u, v in graph["red_edges"]}
                orbit.add(sum(1 << i for i, edge in enumerate(edges) if edge in relabel))
            seen.update(orbit)
            largest = max(orbit, key=lambda m: tuple((m >> i) & 1 for i in range(len(edges))))
            if complete_fixed_edges(normalized, edges, largest) != valid:
                raise ValueError("Lex constraint removed a valid isomorphism class")
            classes += 1
    if len(seen) != 1024 or classes != 34:
        raise ValueError("Incomplete five-vertex control")
    return {"five_vertex_labelled": len(seen), "five_vertex_unlabelled": classes}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=25)
    parser.add_argument("--red", type=int, default=3)
    parser.add_argument("--blue", type=int, default=10)
    parser.add_argument("--no-lex", action="store_true")
    parser.add_argument("--no-degree-cut", action="store_true")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    formula, _ = instance(args.n, args.red, args.blue, not args.no_lex, not args.no_degree_cut)
    formula.write(args.out)
    print(formula.variables, "variables,", len(formula.clauses), "clauses")
