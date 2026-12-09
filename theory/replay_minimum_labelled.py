"""Independent labelled replay of the minimum-degree dual certificates."""

from collections import defaultdict
from hashlib import sha256
from itertools import combinations, permutations, product
import json
import os
from pathlib import Path

from exact.local_driver import check_pressure, restrict


PAIRS = [(i, j) for j in range(6) for i in range(j)]
ROOT_ACTION = tuple((0, *p) for p in permutations(range(1, 6)))
COLOURS = 1 << len(PAIRS)


def emit(phase, step, total, **metrics):
    print("::orx:: " + json.dumps({"phase": phase, "step": step, "of": total, "m": metrics}),
          flush=True)


def masks(word):
    adjacency = [0] * 6
    for bit, (i, j) in enumerate(PAIRS):
        if (word >> bit) & 1:
            adjacency[i] |= 1 << j
            adjacency[j] |= 1 << i
    return adjacency


def rooted_orbits():
    position = {pair: bit for bit, pair in enumerate(PAIRS)}
    actions = [tuple(position[tuple(sorted((p[i], p[j])))] for i, j in PAIRS)
               for p in ROOT_ACTION]
    remaining = set(range(COLOURS))
    orbits = []
    while remaining:
        seed = min(remaining)
        bits = [bit for bit in range(len(PAIRS)) if seed & (1 << bit)]
        orbit = {sum(1 << move[bit] for bit in bits) for move in actions}
        assert orbit <= remaining
        remaining -= orbit
        orbits.append(tuple(sorted(orbit)))
    assert sum(map(len, orbits)) == COLOURS
    return orbits


def term(tag, adj, k, degree):
    endpoints = tuple(map(int, tag[1:]))
    if tag[0] == "e":
        i, j = endpoints
        red = bool(adj[i] & (1 << j))
        common = adj[i] & adj[j] if red else ~(adj[i] | adj[j])
        cap = 2 if red else 9
    else:
        i, = endpoints
        if tag[0] == "l":
            common = ~adj[i]
            cap = 24 - degree
        elif tag[0] == "d":
            common = adj[i]
            cap = degree if i == 0 else 11
        else:
            raise ValueError(tag)
    others = ((1 << k) - 1) - sum(1 << v for v in endpoints)
    return cap - (common & others).bit_count(), common


def row_value(kind, terms, k, outside):
    c, hits = terms[0]
    a = (hits >> k) & 1
    if kind == "linear":
        return outside * a - c
    if isinstance(kind, int):
        second = (hits >> (k + 1)) & 1
        return -outside * (outside - 1) * a * second + 2 * kind * outside * a - kind * (kind + 1)
    d, other_hits = terms[1]
    b = (other_hits >> k) & 1
    second = (other_hits >> (k + 1)) & 1
    mixed_moment = outside * a * b + outside * (outside - 1) * a * second
    return -c*d + outside*(c*b + d*a) - mixed_moment


def row_controls():
    checks = 0
    for a in range(16):
        for b in range(16):
            ka, kb = a.bit_count(), b.bit_count()
            for kind, expected in [
                ("product", -(3-ka)*(2-kb)),
                (1, -(ka-1)*(ka-2)),
            ]:
                samples = []
                for i, j in permutations(range(4), 2):
                    x = (((a >> i) & 1) << 4) | (((a >> j) & 1) << 5)
                    y = (((b >> i) & 1) << 4) | (((b >> j) & 1) << 5)
                    samples.append(row_value(kind, [(3, x), (2, y)], 4, 4))
                assert sum(samples) == len(samples) * expected
                checks += 1
    return checks


def read_rows(record):
    prepared = defaultdict(list)
    for key, weight in record["rows"].items():
        if type(weight) is not int or weight <= 0:
            raise ValueError("certificate weights must be positive integers")
        k, root, op = key.split("/")
        if "*" in op:
            kind, tags = "product", op.split("*")
        elif "@" in op:
            tag, threshold = op.split("@")
            kind, tags = int(threshold), [tag]
        else:
            kind, tags = "linear", [op]
        k = int(k)
        assert (k == 5) == (kind == "linear")
        prepared[k, int(root)].append((kind, tags, weight))
    return prepared


def is_admissible(adj, degree):
    return adj[0].bit_count() <= degree and all(
        not adj[i] & (1 << j) or (adj[i] & adj[j]).bit_count() <= 2 for i, j in PAIRS
    )


def evaluate(path, orbits):
    raw = path.read_bytes()
    record = json.loads(raw)["certificate"]
    degree = record["min_degree"]
    assert record["n"] == 25 and record["max_degree"] == 11
    rows = read_rows(record)
    sums = []
    admissible_masks = 0
    for index, orbit in enumerate(orbits):
        if index % 64 == 0:
            check_pressure()
        total = 0
        accepted = 0
        for word in orbit:
            adj = masks(word)
            if not is_admissible(adj, degree):
                continue
            accepted += 1
            for k in (4, 5):
                root = word & ((1 << (k*(k-1)//2)) - 1)
                for kind, tags, weight in rows[k, root]:
                    terms = [term(tag, adj, k, degree) for tag in tags]
                    total += weight * row_value(kind, terms, k, 25-k)
        assert accepted in (0, len(orbit))
        if accepted:
            admissible_masks += accepted
            sums.append(total)
    assert min(sums) == record["min_column"] and min(sums) > 0
    return {"minimum_degree": degree, "admissible_rooted_orbits": len(sums),
            "admissible_labelled_masks": admissible_masks, "minimum_orbit_sum": min(sums),
            "integer_rows": len(record["rows"]), "certificate_sha256": sha256(raw).hexdigest()}


def run():
    limits = restrict(memory_mib=192, minimum_mib=96)
    emit("controls", 0, 1)
    controls = row_controls()
    try:
        read_rows({"rows": {"5/0/d0": -1}})
    except ValueError:
        pass
    else:
        raise AssertionError("negative certificate weight accepted")
    emit("controls", 1, 1, ordered_sampling_controls=controls + 1)
    emit("replay", 0, 4)
    orbits = rooted_orbits()
    certificates = []
    for degree in (3, 4, 5, 6):
        record = evaluate(Path("certificates/minimum-degree") / f"{degree}.json", orbits)
        assert record["minimum_degree"] == degree
        certificates.append(record)
        print(json.dumps(record), flush=True)
        emit("replay", degree-2, 4, certified_minimum_degrees=degree-2)
    result = {"n": 25, "maximum_degree_assumption": 11, "labelled_masks_per_certificate": COLOURS,
              "rooted_orbits_total": len(orbits), "sampling_and_negative_controls": controls + 1,
              "resources": limits, "certificates": certificates}
    target = Path.home() / ".local/share/openresearch/files/book-ramsey/minimum-degree-labelled-audit"
    target /= os.environ["ORX_RUN_ID"]
    target.mkdir(parents=True, exist_ok=False)
    (target / "audit.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result), flush=True)