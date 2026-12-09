"""Enumerate the fixed rows of the three double attachments in case 7."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path


LOW = range(3)
DOUBLE = (3, 5, 6)
PAIRS = tuple(combinations(LOW, 2))


def vertex_mask(indices):
    return sum(1 << i for i in indices)


def single_groups(low):
    opposite = next(i for i, mask in enumerate(DOUBLE) if not mask >> low & 1)
    incident = 7 ^ (1 << opposite)
    for occupied in range(1, 8):
        if not occupied & (1 << opposite) and occupied != incident:
            continue
        for count in range(1, occupied.bit_count() + 1):
            for partition in combinations(range(1, 8), count):
                if sum(partition) != occupied:
                    continue
                if any(a & b for a, b in combinations(partition, 2)):
                    continue
                yield (0,) * (4 - count) + partition


def red_counts(group):
    return tuple(sum(mask >> i & 1 for mask in group) for i in LOW)


def common_counts(group):
    return tuple(sum(bool(mask >> a & 1 and mask >> b & 1) for mask in group)
                 for a, b in PAIRS)


def maps():
    for low_order in permutations(LOW):
        double_order = tuple(DOUBLE.index(vertex_mask(low_order[i] for i in LOW if mask >> i & 1))
                             for mask in DOUBLE)
        yield low_order, tuple(vertex_mask(double_order[i] for i in LOW if mask >> i & 1)
                               for mask in range(8))


def transform(groups, empty, low_order, attachment_map):
    moved = [()] * 3
    for i, group in enumerate(groups):
        moved[low_order[i]] = tuple(sorted(attachment_map[mask] for mask in group))
    return tuple(moved), tuple(sorted(attachment_map[mask] for mask in empty))


def enumerate_rows():
    singles = tuple(tuple(single_groups(i)) for i in LOW)
    if [len(cell) for cell in singles] != [12, 12, 12]:
        raise ValueError("Unexpected singleton partitions")
    empty_lookup = defaultdict(list)
    for group in combinations_with_replacement(range(8), 7):
        empty_lookup[red_counts(group)].append((group, common_counts(group)))
    actions = tuple(maps())
    classes = []
    sizes = Counter()
    raw = 0
    for groups in product(*singles):
        flat = sum(groups, ())
        s = red_counts(flat)
        if any(s[a] + s[b] < 4 for a, b in PAIRS):
            continue
        shared_singles = common_counts(flat)
        for empty, shared_empty in empty_lookup[tuple(7 - count for count in s)]:
            if any(a + b > 3 for a, b in zip(shared_singles, shared_empty)):
                continue
            raw += 1
            image = {transform(groups, empty, order, mapping) for order, mapping in actions}
            if (groups, empty) != min(image):
                continue
            sizes[tuple(sorted(s))] += 1
            classes.append(dict(single_groups=groups, empty_group=empty, orbit_size=len(image)))
    if sum(c["orbit_size"] for c in classes) != raw:
        raise ValueError("The orbit catalogue is not complete")
    return dict(single_group_partitions=[len(cell) for cell in singles], raw=raw,
                orbit_count=len(classes), orbit_count_by_sorted_single_degrees=[
                    dict(degrees=key, count=sizes[key]) for key in sorted(sizes)
                ], classes=classes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    result = enumerate_rows()
    parser.parse_args().out.write_text(json.dumps(result, separators=(",", ":")) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in result.items() if k != "classes"}))
