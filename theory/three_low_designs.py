"""Generate and screen the low-degree attachment classes for 111 red edges."""

from itertools import combinations, permutations, product
import json
from pathlib import Path


LOW = tuple(range(3))
PAIRS = tuple(combinations(LOW, 2))
OUTSIDE = 22
FULL = 7


def bit(u):
    return 1 << u


def low_neighbors(edges):
    return [sum(bit(w) for w in LOW if tuple(sorted((u, w))) in edges) for u in LOW]


def map_mask(mask, permutation):
    return sum(bit(permutation[u]) for u in LOW if mask & bit(u))


def canonical(counts, adjacency):
    orbit = []
    for perm in permutations(LOW):
        if any(bool(adjacency[u] & bit(v)) != bool(adjacency[perm[u]] & bit(perm[v]))
               for u, v in PAIRS):
            continue
        mapped = [0] * 8
        for mask, count in enumerate(counts):
            mapped[map_mask(mask, perm)] = count
        orbit.append(tuple(mapped))
    return min(orbit)


def attachments(edges):
    inner = low_neighbors(edges)
    target = [8 - mask.bit_count() for mask in inner]
    limits = [2 - (inner[u] & inner[v]).bit_count() for u, v in PAIRS]
    saturated = {u for u in LOW if inner[u].bit_count() == 1}
    classes = set()
    for triples in range(1 + min(limits)):
        ranges = [range(cap + 1 - triples) for cap in limits]
        for doubles in product(*ranges):
            if any((u in saturated or v in saturated) and k + triples != cap
                   for (u, v), k, cap in zip(PAIRS, doubles, limits)):
                continue
            counts = [0] * 8
            counts[FULL] = triples
            for (u, v), k in zip(PAIRS, doubles):
                counts[bit(u) | bit(v)] = k
            for u in LOW:
                counts[bit(u)] = target[u] - sum(counts[mask] for mask in range(1, 8)
                                                if mask & bit(u))
            counts[0] = OUTSIDE - sum(counts)
            if min(counts) >= 0:
                classes.add(canonical(counts, inner))
    return sorted(classes)


def row_domains(edges, counts):
    inner = low_neighbors(edges)
    exact_red = {u for u in LOW if inner[u].bit_count() == 1}
    exact_blue = set(exact_red)
    for u in LOW:
        for w in LOW:
            if inner[u] & bit(w):
                common = (inner[u] & inner[w]).bit_count()
                common += sum(n for mask, n in enumerate(counts) if mask & bit(u) and mask & bit(w))
                if common == 1:
                    exact_blue.add(u)
    domain_counts = {}
    for mask, multiplicity in enumerate(counts):
        if not multiplicity:
            continue
        cap = [2 if mask & bit(u) else 3 for u in LOW]
        fixed_overlap = [(mask & inner[u]).bit_count() for u in LOW]
        exact = [u in exact_red if mask & bit(u) else u in exact_blue for u in LOW]
        needed = 9 - mask.bit_count()
        slots = [k - int(q == mask) for q, k in enumerate(counts)]
        accepted = 0
        for assignment in product(*(range(min(needed, available) + 1) for available in slots)):
            if sum(assignment) != needed:
                continue
            common = [fixed_overlap[u] + sum(x for q, x in enumerate(assignment) if q & bit(u))
                      for u in LOW]
            if all(common[u] == cap[u] if exact[u] else common[u] <= cap[u] for u in LOW):
                accepted += 1
        domain_counts[mask] = accepted
    return dict(exact_red=list(sorted(exact_red)), exact_blue=list(sorted(exact_blue)),
                exterior_row_domain_counts=domain_counts,
                excluded_by_empty_exterior_row=0 in domain_counts.values())


def main():
    cases = []
    for name, edges in (("P3", ((0, 1), (1, 2))), ("C3", PAIRS)):
        for count in attachments(edges):
            cases.append(dict(low_graph=name, low_red_edges=edges, attachment_counts=count,
                              exterior_masks=[mask for mask, size in enumerate(count) for _ in range(size)],
                              **row_domains(edges, count)))
    counts = {name: sum(row["low_graph"] == name for row in cases) for name in ("P3", "C3")}
    if counts != {"P3": 2, "C3": 5}:
        raise ValueError(f"Unexpected low-degree classification: {counts}")
    result = dict(n=25, maximum_red_degree=9, red_edges=111, low_vertices=[0, 1, 2],
                  mask_interpretation="Bit i is a red edge to low vertex i.", cases=cases)
    destination = Path(__file__).resolve().with_name("three-low-cases.json")
    destination.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    for case in cases:
        print(case["low_graph"], case["attachment_counts"], case["exterior_row_domain_counts"],
              case["excluded_by_empty_exterior_row"])


if __name__ == "__main__":
    main()
