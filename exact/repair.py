"""Certified Hamming-ball repair by adding individual forbidden monochromatic books."""

import argparse
import itertools
import json
import math
import os
import shutil
import tempfile
import time
from pathlib import Path

from .cadical import digest, native_controls, solve_formula, solver_path
from .cyclic import triangle_score, write_json
from .general import at_most
from .local_driver import check_pressure, restrict
from .page_cnf import Formula
from .repair_audit import audit


class Books:
    def __init__(self, center, red, blue):
        self.n = center["n"]
        self.red, self.blue = red, blue
        self.edges = list(itertools.combinations(range(self.n), 2))
        self.ids = {pair: i for i, pair in enumerate(self.edges, 1)}
        self.order = list(self.ids.values())
        self.center = {tuple(sorted(e)) for e in center["red_edges"]}
        if len(self.center) != len(center["red_edges"]) or not self.center.issubset(self.ids):
            raise ValueError("Invalid center graph")
        self.clauses = {}

    def add(self, edge_set, near, per_spine=None):
        """Add actual books, optionally including all books one edge from occurrence."""
        old = len(self.clauses)
        for u, v in self.edges:
            for color, threshold in [(1, self.red), (0, self.blue)]:
                budget = int(near) - (((u, v) in edge_set) != color)
                if budget < 0:
                    continue
                present, one_away = [], []
                for w in range(self.n):
                    if w in (u, v):
                        continue
                    first = tuple(sorted((u, w)))
                    second = tuple(sorted((v, w)))
                    cost = int((first in edge_set) != color) + int((second in edge_set) != color)
                    if cost == 0:
                        present.append(w)
                    elif cost == 1:
                        one_away.append(w)
                pages = itertools.combinations(present, threshold)
                if budget == 1:
                    almost = (tuple(sorted((*part, w))) for part in itertools.combinations(present, threshold - 1)
                              for w in one_away)
                    pages = itertools.chain(pages, almost)
                if per_spine is not None:
                    pages = itertools.islice(pages, per_spine)
                for chosen in pages:
                    book = (color, u, v, *chosen)
                    if book in self.clauses:
                        continue
                    required = [(u, v)]
                    for w in chosen:
                        required.extend([tuple(sorted((u, w))), tuple(sorted((v, w)))])
                    self.clauses[book] = tuple(self.ids[e] if (e in self.center) == color else -self.ids[e]
                                               for e in required)
        return len(self.clauses) - old

    def formula(self, radius, ordered, minimum_degree, maximum_degree):
        formula = Formula(len(self.edges))
        at_most(formula, self.order, radius)
        if minimum_degree or maximum_degree < self.n - 1:
            # A seed-red edge becomes blue exactly when it is flipped.
            for v in range(self.n):
                blue_literals = [i if e in self.center else -i for e, i in self.ids.items() if v in e]
                at_most(formula, blue_literals, self.n - 1 - minimum_degree)
                at_most(formula, [-lit for lit in blue_literals], maximum_degree)
        formula.clauses.extend(self.clauses[book] for book in ordered)
        return formula

    def coloring(self, values):
        changes = {e for e, i in self.ids.items() if i in values}
        edges = self.center ^ changes
        return changes, edges, {"n": self.n, "red_edges": [list(e) for e in sorted(edges)]}


def preserve(trial, target, source, catalog, ordered, radius, result):
    target.mkdir()
    for name in ("general.cnf", "trace.lrat", "solver.log", "solution.txt"):
        if (trial / name).is_file():
            shutil.copyfile(trial / name, target / name)
    shutil.copyfile(source, target / "center.json")
    write_json(target / "books.json", {"radius": radius, "red": catalog.red, "blue": catalog.blue,
                                      "counter_order": catalog.order, "books": ordered})
    result["replay_solver_args"] = [Path(result["command"][0]).name, *result["command"][1:-3],
                                    "solution.txt", "general.cnf", "trace.lrat"]


def disjoint_packing(catalog):
    """Select existing books with disjoint edge sets. Every repair must hit each one."""
    remaining = [(b, frozenset(catalog.clauses[b])) for b in itertools.islice(catalog.clauses, 512)]
    packing = []
    while remaining:
        b, edges = min(remaining, key=lambda item: (
            sum(not item[1].isdisjoint(other) for _, other in remaining), item[0][1:]))
        if min(edges) <= 0:
            raise AssertionError("Packing must use books present before any edit")
        packing.append(b)
        remaining = [(item, block) for item, block in remaining if edges.isdisjoint(block)]
    return packing


def unit_hints(clauses, new_clause):
    """Find an explicit unit-propagation chain for a short packing lemma."""
    assigned = {-lit for lit in new_clause}
    hints = []
    while True:
        before = len(assigned)
        for index, clause in enumerate(clauses, 1):
            if any(lit in assigned for lit in clause):
                continue
            unset = [lit for lit in clause if -lit not in assigned]
            if not unset:
                return hints + [index]
            if len(unset) == 1:
                assigned.add(unset[0])
                hints.append(index)
        if len(assigned) == before:
            raise ValueError("Packing lemma was not derivable by unit propagation")


def certify_packing(catalog, packing, source, out):
    """Group each disjoint book in the counter, then prove the j-th hit by induction."""
    radius = len(packing) - 1
    groups = [sorted(catalog.clauses[b]) for b in packing]
    first = [edge for group in groups for edge in group]
    used = set(first)
    if len(used) != len(first):
        raise ValueError("Books share edges")
    catalog.order = first + [i for i in catalog.order if i not in used]
    formula = catalog.formula(radius, packing, 0, catalog.n - 1)
    target = out / f"radius-{radius}"
    target.mkdir()
    formula.write(target / "general.cnf")
    prefix_length = 0
    learned = []
    for j, group in enumerate(groups[:-1], 1):
        prefix_length += len(group)
        before = sum(min(i, radius) for i in range(1, prefix_length))
        learned.append((len(catalog.edges) + before + j,))
    learned.append(())
    with (target / "trace.lrat").open("w", encoding="ascii", newline="\n") as stream:
        for lemma in learned:
            hints = unit_hints(formula.clauses, lemma)
            print(len(formula.clauses) + 1, *lemma, 0, *hints, 0, file=stream)
            formula.clauses.append(lemma)
    shutil.copyfile(source, target / "center.json")
    write_json(target / "books.json", {"radius": radius, "red": catalog.red, "blue": catalog.blue,
                                      "counter_order": catalog.order, "books": packing})
    result = {"status": "UNSAT", "radius": radius, "certified_unsat": 1,
              "method": "edge-disjoint monochromatic books", "seed_sha256": digest(source),
              "replay": audit(target), "ball_size": sum(math.comb(len(catalog.edges), k)
                                                       for k in range(radius + 1))}
    write_json(target / "result.json", result)
    return result


def repair_radius(catalog, source, radius, out, solver, best, deadline, minimum_degree, maximum_degree):
    """Find a real graph, or exclude the entire fixed-label ball with pure book clauses."""
    target = out / f"radius-{radius}"
    history = []
    conditioned = minimum_degree > 0 or maximum_degree < catalog.n - 1
    for step in range(1, 81):
        check_pressure()
        remaining = deadline - time.monotonic()
        if remaining < 0.5:
            result = {"status": "UNKNOWN", "radius": radius, "rounds": history, "reason": "center time limit"}
            write_json(out / f"radius-{radius}-incomplete.json", result)
            return result
        ordered = sorted(catalog.clauses)
        low, high = (minimum_degree, maximum_degree) if conditioned else (0, catalog.n - 1)
        with tempfile.TemporaryDirectory() as temp:
            trial = Path(temp) / "solve"
            result, model = solve_formula(trial, solver, catalog.formula(radius, ordered, low, high),
                                          31001, 50000, min(20, remaining), check_proof=not conditioned)
            history.append({"round": step, "degree_interval": [low, high], "books": len(ordered),
                            "native": result["status"], "conflicts": result["stats"].get("conflicts", 0),
                            "seconds": result["elapsed_seconds"]})
            if result["status"] == "UNSAT" and conditioned:
                # Only a second UNSAT without degree assumptions is published as a full ball exclusion.
                conditioned = False
                continue
            status = result["status"]
            if model is not None:
                changes, edge_set, graph = catalog.coloring(model)
                if len(changes) > radius:
                    raise AssertionError("Cardinality bound failed on the solver assignment")
                score = triangle_score(graph, catalog.red, catalog.blue)
                history[-1].update(violated=score[0], excess=score[1], flips=len(changes))
                if score < tuple(best["score"]):
                    best.update(score=score, changes=sorted(changes), radius=radius, round=step)
                    write_json(out / "best.json", graph)
                    write_json(out / "best-metrics.json", best)
                if score == (0, 0):
                    write_json(out / "witness.json", graph)
                else:
                    if not catalog.add(edge_set, near=False, per_spine=64):
                        raise AssertionError("A SAT assignment repeats a previously forbidden book")
                    continue
            preserve(trial, target, source, catalog, ordered, radius, result)
            result.update(status=status, radius=radius, seed_sha256=digest(source), rounds=history,
                          red_degree_interval_used=[low, high], lex=False,
                          ball_size=sum(math.comb(len(catalog.edges), k) for k in range(radius + 1)))
            if status == "UNSAT":
                if conditioned or not result["certified_unsat"]:
                    raise ValueError(f"Missing degree-free proof: {result.get('replay_issue')}")
                result["independent_input_check"] = audit(target, proof=False)
            write_json(target / "result.json", result)
            return result
    result = {"status": "UNKNOWN", "radius": radius, "rounds": history, "reason": "refinement limit"}
    write_json(out / f"radius-{radius}-incomplete.json", result)
    return result


def repair(source, out, solver, radii, seconds, minimum_degree, red=3, blue=10, maximum_degree=None):
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise FileExistsError(f"Choose an empty output directory: {out}")
    graph = json.loads(source.read_bytes())
    catalog = Books(graph, red, blue)
    if maximum_degree is None:
        maximum_degree = catalog.n - 1
    if (min(red, blue) < 1 or not 0 <= minimum_degree <= maximum_degree < catalog.n or
            any(not 0 <= r <= len(catalog.edges) for r in radii)):
        raise ValueError("Invalid degree or radius")
    start = time.monotonic()
    catalog.add(catalog.center, near=False, per_spine=64)
    packing = disjoint_packing(catalog)
    packing_result = certify_packing(catalog, packing, source, out) if packing else None
    catalog.add(catalog.center, near=True, per_spine=256)
    base_books = len(catalog.clauses)
    best = {"score": triangle_score(graph, red, blue), "changes": [], "radius": 0, "round": 0}
    write_json(out / "best.json", graph)
    write_json(out / "best-metrics.json", best)
    results = [packing_result] if packing_result else []
    lower = packing_result["radius"] if packing_result else -1
    pending = sorted(r for r in set(radii) if r > lower)
    while pending and time.monotonic() < start + seconds:
        radius = pending.pop(0)
        result = repair_radius(catalog, source, radius, out, solver, best, start + seconds,
                               minimum_degree, maximum_degree)
        short = {"radius": radius, "status": result["status"], "rounds": len(result["rounds"]),
                 "degree_free_certificate": bool(result.get("certified_unsat")),
                 "ball_size": result.get("ball_size"), "best": list(best["score"])}
        results.append(short)
        write_json(out / "progress.json", results)
        print("Repair radius", json.dumps(short, sort_keys=True), flush=True)
        if result["status"] == "SAT":
            break
        if result["status"] == "UNSAT":
            lower = radius
        else:
            midpoint = (lower + radius) // 2
            pending = [midpoint] if lower < midpoint < radius else []
    summary = {"center_sha256": digest(source), "n": catalog.n, "initial_book_cuts": base_books,
               "red_degree_interval_for_probes": [minimum_degree, maximum_degree], "best": best,
               "largest_certified_radius": lower, "witness": (out / "witness.json").exists(),
               "radii": results, "elapsed_seconds": round(time.monotonic() - start, 3)}
    write_json(out / "summary.json", summary)
    return summary


def local_controls(solver):
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        center = root / "center.json"
        all_edges = list(itertools.combinations(range(5), 2))
        write_json(center, {"n": 5, "red_edges": all_edges})
        distances = []
        for mask in range(1 << len(all_edges)):
            edges = [e for i, e in enumerate(all_edges) if mask & (1 << i)]
            if triangle_score({"n": 5, "red_edges": edges}, 1, 1) == (0, 0):
                distances.append(len(all_edges) - len(edges))
        result = repair(center, root / "out", solver, (4, 5), 20, 2, red=1, blue=1)
        if min(distances) != 5 or result["largest_certified_radius"] != 4 or not result["witness"]:
            raise AssertionError("Misclassified the complete small-order Hamming ball")
        audit(root / "out/radius-4")
        return {"exhaustive_graphs": 1024, "nearest_witness_distance": 5, "certified_radius": 4}


def run():
    solver = solver_path()
    print("General controls", json.dumps(native_controls(solver)), flush=True)
    print("Hamming controls", json.dumps(local_controls(solver)), flush=True)
    root = Path.home() / ".local/share/openresearch/files/book-ramsey/hamming-25" / os.environ["ORX_RUN_ID"]
    origins = [("rewire-best", "7b74d02513cc500a0e84769d65cbe7e6546db1870b3264ebcac594f5545959e3"),
               ("min-spines", "f115774ccd32f49d3e355abb95a3491d094b521fddbafbf6966de22329558362"),
               ("min-excess", "378d53a27fb0b3f44dce0d9698a4b4b0506ab2fc8804eb6c54e16e41f0e7e1cd")]
    print("::orx:: " + json.dumps({"phase": "repair", "step": 0, "of": len(origins)}), flush=True)
    for i, (name, expected) in enumerate(origins, 1):
        path = Path(__file__).with_name("seeds") / f"{name}.json"
        if digest(path) != expected:
            raise ValueError(f"Seed file hash mismatch for {name}")
        result = repair(path, root / name, solver, (8, 10, 12, 16), 90, 7, maximum_degree=10)
        print("Repair summary", name, json.dumps(result, sort_keys=True), flush=True)
        print("::orx:: " + json.dumps({"phase": "repair", "step": i, "of": len(origins), "m": {
            f"radius_{i}": result["largest_certified_radius"], f"best_violated_{i}": result["best"]["score"][0],
            f"best_excess_{i}": result["best"]["score"][1], "found_witness": int(result["witness"])}}), flush=True)
        if result["witness"]:
            break


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("center", type=Path, nargs="?")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--solver", type=Path)
    parser.add_argument("--radii", type=int, nargs="+", default=[4, 8, 12, 16])
    parser.add_argument("--seconds", type=float, default=90)
    parser.add_argument("--min-red-degree", type=int, default=0)
    parser.add_argument("--max-red-degree", type=int)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if not args.self_test and (args.center is None or args.out is None):
        parser.error("A center graph and --out are required")
    print("Limits", restrict(memory_mib=512, minimum_mib=192))
    solver = solver_path(args.solver)
    if args.self_test:
        print(local_controls(solver))
    else:
        print(repair(args.center.resolve(), args.out.resolve(), solver, args.radii,
                     args.seconds, args.min_red_degree, maximum_degree=args.max_red_degree))
