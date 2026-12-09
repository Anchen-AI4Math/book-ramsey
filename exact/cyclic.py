"""Exact census, normalized DIMACS and a positive-hint LRAT proof for two odd cycles."""

import argparse
import hashlib
import itertools
import json
import math
import platform
import shutil
import tempfile
from dataclasses import dataclass
from pathlib import Path

from .lrat import replay
from .page_cnf import Domain, Formula, Spine, encode_spine


VERSION = "two-block-census-lrat/1"


def cross_orbits(p):
    """Orbit of C under j -> u*j+t, with u a unit. Keep the least integer mask."""
    covered = set()
    result = {}
    for mask in range(1 << p):
        if mask in covered:
            continue
        points = [j for j in range(p) if mask & (1 << j)]
        orbit = {sum(1 << ((u * j + t) % p) for j in points)
                 for u in range(1, p) if math.gcd(u, p) == 1 for t in range(p)}
        if min(orbit) != mask or not covered.isdisjoint(orbit):
            raise AssertionError("Invalid affine orbit partition")
        covered.update(orbit)
        result[mask] = len(orbit)
    return result


class Family:
    def __init__(self, p, red, blue):
        if p < 3 or p % 2 == 0 or min(red, blue) < 1:
            raise ValueError("Expected odd block size >=3 and positive book sizes")
        self.p = p
        self.h = p // 2
        self.red, self.blue = red, blue
        self.reps = ([(0, j) for j in range(1, self.h + 1)] +
                     [(p, p + j) for j in range(1, self.h + 1)] +
                     [(0, p + j) for j in range(p)])
        self.spines = [Spine(self.edge(u, v), tuple(
            (self.edge(u, w), self.edge(v, w)) for w in range(2 * p) if w not in (u, v)
        )) for u, v in self.reps]
        self.masks = range(1 << self.h)
        self.orbits = cross_orbits(p)

    def edge(self, u, v):
        if u == v:
            raise ValueError("No loops")
        u, v = sorted((u, v))
        if u < self.p <= v:
            return 2 * self.h + 1 + (v - self.p - u) % self.p
        d = v - u
        return (self.h if u >= self.p else 0) + min(d, self.p - d)

    def bits(self, a, b, c):
        return a | (b << self.h) | (c << (2 * self.h))

    def graph(self, a, b, c):
        flags = self.bits(a, b, c)
        return {"n": 2 * self.p, "red_edges": [
            [u, v] for u, v in itertools.combinations(range(2 * self.p), 2)
            if is_red(flags, self.edge(u, v))]}

    def limits(self, flags, spine):
        return self.red if is_red(flags, spine.edge) else self.blue

    def local(self, group, mask, cross):
        flags = self.bits(mask if group == 0 else 0, mask if group == 1 else 0, cross)
        excess = []
        bad = None
        for index in range(group * self.h, (group + 1) * self.h):
            spine = self.spines[index]
            extra = max(0, sum(active_pages(spine, flags)) - self.limits(flags, spine) + 1)
            excess.append(extra)
            if extra and bad is None:
                bad = index
        contributions = []
        for spine in self.spines[2 * self.h:]:
            # Third vertices are ordered by label; each block contributes p-1 vertices.
            start = group * (self.p - 1)
            sides = spine.sides[start:start + self.p - 1]
            color = is_red(flags, spine.edge)
            contributions.append(sum(is_red(flags, l) == color == is_red(flags, r)
                                     for l, r in sides))
        return Local(sum(x > 0 for x in excess), sum(excess), bad, contributions)


def is_red(flags, variable):
    return (flags >> (variable - 1)) & 1


def active_pages(spine, flags):
    color = is_red(flags, spine.edge)
    return [is_red(flags, left) == color == is_red(flags, right) for left, right in spine.sides]


@dataclass
class Local:
    violated: int
    excess: int
    bad: int | None
    cross_pages: list


def join(left, right, caps):
    violated = left.violated + right.violated
    excess = left.excess + right.excess
    bad = None
    for j, (a, b, cap) in enumerate(zip(left.cross_pages, right.cross_pages, caps)):
        extra = a + b - cap
        if extra > 0:
            violated += 1
            excess += extra
            if bad is None:
                bad = j
    return violated, excess, bad


class Instance:
    def __init__(self, family):
        self.family = family
        h, p = family.h, family.p
        self.formula = Formula(2 * h + p)
        self.domains = [
            Domain(self.formula, range(1, h + 1), family.masks),
            Domain(self.formula, range(h + 1, 2 * h + 1), family.masks),
            Domain(self.formula, range(2 * h + 1, 2 * h + p + 1), family.orbits),
        ]
        self.counters = [
            {sign: encode_spine(self.formula, spine, sign, threshold)
             for sign, threshold in [(1, family.red), (-1, family.blue)]}
            for spine in family.spines
        ]


class Proof:
    def __init__(self, instance, stream):
        self.instance, self.stream = instance, stream
        self.last_id = len(instance.formula.clauses)

    def add(self, domains, hints):
        self.last_id += 1
        literals = [-self.instance.domains[i].selector[m] for i, m in domains]
        print(self.last_id, *literals, 0, *hints, 0, file=self.stream)
        return self.last_id

    def conflict(self, selected, spine_index):
        family = self.instance.family
        values = dict(selected)
        flags = family.bits(values.get(0, 0), values.get(1, 0), values[2])
        spine = family.spines[spine_index]
        sign = 1 if is_red(flags, spine.edge) else -1
        hints = [hint for i, mask in selected for hint in self.instance.domains[i].links[mask]]
        hints += self.instance.counters[spine_index][sign].conflict(active_pages(spine, flags))
        return self.add(selected, hints)

    def exclude_cross(self, c, lefts, rights, pair_conflicts):
        a_domain, b_domain, _ = self.instance.domains
        a_hints, b_hints = {}, {}
        for a, row in enumerate(lefts):
            if row.bad is not None:
                a_hints[a] = self.conflict([(2, c), (0, a)], row.bad)
        if len(a_hints) != len(lefts):
            for b, row in enumerate(rights):
                if row.bad is not None:
                    b_hints[b] = self.conflict([(2, c), (1, b)], row.bad)
            for a in range(len(lefts)):
                if a in a_hints:
                    continue
                hints = []
                for b in range(len(rights)):
                    if b in b_hints:
                        hints.append(b_hints[b])
                    else:
                        hints.append(self.conflict([(2, c), (0, a), (1, b)],
                                                    pair_conflicts[a, b]))
                a_hints[a] = self.add([(2, c), (0, a)], hints + [b_domain.cover])
        return self.add([(2, c)], list(a_hints.values()) + [a_domain.cover])


def write_json(path, value):
    path.write_bytes((json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode())


def census(family, out, check_resources=lambda: None):
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise FileExistsError(f"Choose an empty output directory: {out}")
    instance = Instance(family)
    cnf_path, lrat_path = out / "family.cnf", out / "family.lrat"
    instance.formula.write(cnf_path)
    covered = feasible = normalized = 0
    lex_best, excess_best = (math.inf, math.inf), (math.inf, math.inf)
    counts = {"lex": 0, "excess": 0}
    best_params = {}
    blocked = []
    with tempfile.TemporaryFile(mode="w+", encoding="ascii", newline="\n") as stream:
        proof = Proof(instance, stream)
        for c, weight in family.orbits.items():
            check_resources()
            lefts = [family.local(0, a, c) for a in family.masks]
            rights = [family.local(1, b, c) for b in family.masks]
            caps = [(family.red if c & (1 << j) else family.blue) - 1 for j in range(family.p)]
            pair_conflicts, found = {}, False
            for a, left in enumerate(lefts):
                for b, right in enumerate(rights):
                    v, e, bad = join(left, right, caps)
                    score = v * family.p, e * family.p
                    covered += weight
                    normalized += 1
                    if v == 0:
                        feasible += weight
                        found = True
                    elif left.bad is None and right.bad is None:
                        pair_conflicts[a, b] = 2 * family.h + bad
                    if score < lex_best:
                        lex_best, best_params["lex"], counts["lex"] = score, (a, b, c), 0
                    if score == lex_best:
                        counts["lex"] += weight
                    if score[::-1] < excess_best:
                        excess_best, best_params["excess"], counts["excess"] = score[::-1], (a, b, c), 0
                    if score[::-1] == excess_best:
                        counts["excess"] += weight
            if not found and feasible == 0:
                blocked.append(proof.exclude_cross(c, lefts, rights, pair_conflicts))
        if covered != 1 << (2 * family.h + family.p):
            raise AssertionError("Full labelled parameter cube was not covered")
        verification = {}
        if feasible == 0:
            proof.add([], blocked + [instance.domains[2].cover])
            stream.seek(0)
            with lrat_path.open("w", encoding="ascii", newline="\n") as target:
                shutil.copyfileobj(stream, target)
            verification = replay(cnf_path, lrat_path)
    for key, params in best_params.items():
        write_json(out / f"best-{key}.json", family.graph(*params))
    names = ["family.cnf", "best-lex.json", "best-excess.json"]
    if feasible == 0:
        names.append("family.lrat")
    result = {
        "solver": VERSION, "python": platform.python_version(), "seed": None,
        "n": 2 * family.p, "red": family.red, "blue": family.blue,
        "cross_orbits": len(family.orbits), "normalized_assignments": normalized,
        "labelled_assignments": covered, "labelled_solutions": feasible,
        "min_violated_then_excess": lex_best, "min_excess_then_violated": excess_best,
        "labelled_ties_after_both_criteria": counts, "best_masks_A_B_C": best_params,
        "cnf_variables": instance.formula.variables, "cnf_clauses": len(instance.formula.clauses),
        **verification,
        "sha256": {n: hashlib.sha256((out / n).read_bytes()).hexdigest() for n in names},
    }
    write_json(out / "summary.json", result)
    return result


def triangle_score(graph, red, blue):
    """Small-order control using actual triples and counting all three spines."""
    red_edges = {tuple(pair) for pair in graph["red_edges"]}
    counts = dict.fromkeys(itertools.combinations(range(graph["n"]), 2), 0)
    for x, y, z in itertools.combinations(range(graph["n"]), 3):
        sides = [(x, y), (x, z), (y, z)]
        if len({edge in red_edges for edge in sides}) == 1:
            for edge in sides:
                counts[edge] += 1
    extras = [max(0, v - (red if edge in red_edges else blue) + 1) for edge, v in counts.items()]
    return sum(x > 0 for x in extras), sum(extras)


def controls():
    checks = 0
    for red, blue in [(1, 1), (2, 3), (3, 10)]:
        family = Family(3, red, blue)
        scores = []
        for c in range(1 << family.p):
            caps = [(red if (c >> j) & 1 else blue) - 1 for j in range(family.p)]
            for a, b in itertools.product(family.masks, repeat=2):
                local = join(family.local(0, a, c), family.local(1, b, c), caps)
                actual = triangle_score(family.graph(a, b, c), red, blue)
                if tuple(x * family.p for x in local[:2]) != actual:
                    raise AssertionError("Per-orbit score and direct triangle score differ")
                scores.append(actual)
                checks += 1
        with tempfile.TemporaryDirectory() as temp:
            result = census(family, Path(temp))
            if result["labelled_solutions"] != scores.count((0, 0)) or result["min_violated_then_excess"] != min(scores):
                raise AssertionError("Small-order census differs from all labelled assignments")
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--block", type=int, default=13)
    parser.add_argument("--red", type=int, default=3)
    parser.add_argument("--blue", type=int, default=10)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print("Small-order checks:", controls())
    print(json.dumps(census(Family(args.block, args.red, args.blue), args.out), sort_keys=True))


if __name__ == "__main__":
    main()
