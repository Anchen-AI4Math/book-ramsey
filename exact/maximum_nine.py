"""Replay the complete maximum-red-degree-nine branch against a local artifact tree."""

import argparse
from hashlib import file_digest
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import comb
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from exact import cycle_outer, five_low_replay, seven, triangle_five, triangle_six
from exact import triangle_seven, triangle_seven_last
from exact.local_driver import check_pressure
from exact.lrat import replay
from verification import audit_five_low


ROOT = Path.home() / ".local/share/openresearch/files/book-ramsey"
THEORY = Path("theory-certificates")
SEVEN = Path("seven-low-sat/5384e04f-cb09-4a6b-ac49-0cdbe29099b0")
FIVE = THEORY / "five-low-sat/befa5ab8-45f0-414f-99e2-d03081c6ca49"
FIVE_SPLIT = THEORY / "five-low-sat/7fb7362d-fa20-4626-8785-0b7b8a144cec"
PATHS = THEORY / "three-low-sat"
PATH_COVERAGE = PATHS / "32d7a342-a23a-41e5-b264-bde2f1f84596/path-coverage.json"
CYCLES = THEORY / "three-low-cycles/ce90a628-a1b9-42a5-8326-84f108415bc0"
TRI5 = Path("three-low-triangle-five/9b0db6fc-42a7-4d0e-b01e-10a3dac27478")
TRI6 = Path("three-low-triangle-six/98afbb91-8eaa-48fc-a177-fb153efd0e38")
TRI7 = Path("three-low-triangle-seven") / triangle_seven_last.PARENT
TRI7_FINAL = Path("three-low-triangle-seven-final/4feb12a6-3ad6-44d2-a25b-5f7c9583665c")
EIGHT = Path("eight-cycle-outer/fecf4860-536f-4291-bed0-d6caed68fbef")


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def degree_partition():
    def f(d):
        return 3 * d * d - 65 * d + 336

    degrees = range(10)
    assert all(f(d) >= 168 - 20 * d for d in degrees)
    assert min(map(f, degrees)) == -6
    # A blue neighbour of an r-root has at least 14-r red neighbours in T.
    eliminated = [r for r in degrees if 14 - r > 9]
    lower = {}
    for r in range(5, 8):
        neighbor_sum = 3 * r + (24 - r) * (r - 5)
        lower[r] = f(r) + 168 * r - 20 * neighbor_sum - 6 * (24 - r)
    assert eliminated == list(range(5)) and lower == {5: 512, 6: 234, 7: 2}
    choices = [x for x in range(26) if (225 - x) % 2 == 0 and x*f(8)+(25-x)*f(9) <= 0]
    assert choices == [1, 3, 5, 7, 9]
    # For nine low vertices, k>=4 on A. The binomial minorants yield
    # twice the sum of k, less 2 per low vertex and 3 per high vertex.
    assert all(comb(k, 2) >= 2*k-2 for k in range(4, 10))
    assert all(comb(k, 2) >= 2*k-3 for k in degrees)
    floor = 2*8*9 - 2*9 - 3*16
    ceiling = 2*comb(9, 2)
    assert floor == 78 and ceiling == 72
    return {"eliminated_low_roots": eliminated + list(lower), "goodman_lower": lower,
            "nine_low_pair_bounds": [floor, ceiling],
            "low_count_by_edges": {(225-x)//2: x for x in choices if x != 9}}


def proof(directory, row, binary=False, regenerate=None):
    check_pressure()
    formula, trace = directory / "formula.cnf", directory / "proof.lrat"
    cnf_sha, proof_sha = sha(formula), sha(trace)
    require((cnf_sha, proof_sha) == (row["cnf_sha256"], row["proof_sha256"]), "Proof digest mismatch")
    if regenerate is not None:
        generated = directory / "regenerated.cnf"
        regenerate().write(generated)
        require(sha(generated) == cnf_sha, "Regenerated clauses disagree")
    result = replay(formula, trace, binary=binary)
    require(result == row["lrat"], "The replay disagrees with the manifest")
    return {**result, "cnf_sha256": cnf_sha, "proof_sha256": proof_sha}


def zipped_proof(path, row, regenerate=None):
    with TemporaryDirectory() as temp, ZipFile(path) as archive:
        folder = Path(temp)
        for name in ("formula.cnf", "proof.lrat"):
            with archive.open(name) as source, (folder/name).open("wb") as dest:
                shutil.copyfileobj(source, dest)
        return proof(folder, row, regenerate=regenerate)


def seven_low(root):
    folder = root / SEVEN
    result = seven.audit_directory(folder)
    cases = read(folder / "cases.json")
    assert len(cases) == result["certified_cells"] == 19
    assert sum(c["triple_orbit_size"] for c in cases) == 70
    hashes = []
    for case in cases:
        sub = folder / f"case-{case['case']:03d}" / case["stage"]
        saved = read(sub / "result.json")
        cnf, trace = sha(sub / "general.cnf"), sha(sub / "trace.lrat")
        assert (cnf, trace, case["proof_additions"]) == (
            saved["cnf_sha256"], saved["trace_sha256"], saved["replay"]["lrat_additions"])
        hashes.append({"case": case["case"], "cnf_sha256": cnf, "proof_sha256": trace})
    return {**result, "attachment_weight": 70, "certificates": hashes}


def five_low(root):
    controls = five_low_replay.gadget_controls()
    originals = read(root / FIVE / "manifest.json")["cases"]
    splits = read(root / FIVE_SPLIT / "manifest.json")["cases"]
    canon = audit_five_low.canonical
    directory = set()
    labelled = 0
    for low in audit_five_low.low_classes():
        for rows, cols in audit_five_low.designs_of(low):
            assert not audit_five_low.check_design(rows, cols)
            directory.add(canon(rows, cols))
            labelled += 1
    archived = {canon(tuple(c["low"]), tuple(c["columns"])) for c in originals}
    assert directory == archived and len(directory) == len(originals) == 37 and labelled == 136
    open_rows = [c for c in originals if c["status"] != "UNSAT"]
    assert len(open_rows) == 1 and sorted(c["empty_class_edges"] for c in splits) == list(range(4))
    parent = open_rows[0]
    assert parent["columns"].count(0) == 3
    assert all(c["columns"] == parent["columns"] and c["low"] == parent["low"] for c in splits)
    records = []
    for base, cases in [(FIVE, [c for c in originals if c["status"] == "UNSAT"]), (FIVE_SPLIT, splits)]:
        for c in cases:
            assert c["status"] == "UNSAT"
            low, masks = c["low"], c["columns"]
            assert five_low_replay.remaining_deficits(low, masks) == c["low_residual"]
            def generate():
                return five_low_replay.rebuild(low, masks, c.get("empty_class_edges"))
            checked = zipped_proof(root/base/(c["case"] + ".zip"), c, generate)
            records.append({"case": c["case"], **checked})
    return {"labelled_designs": labelled, "representatives": len(directory), "counter_controls":controls,
            "certified_cells": len(records), "lrat_additions": sum(r["lrat_additions"] for r in records),
            "certificates": records}


def attachment_key(shape, counts):
    perms = permutations(range(3)) if shape == "C3" else [(0, 1, 2), (2, 1, 0)]
    return shape, min(tuple(counts[sum(1 << p[i] for i in range(3) if mask & (1 << i))]
                            for mask in range(8)) for p in perms)


def three_low_catalogue(root):
    pairs = (3, 5, 6)
    keys = set()
    for shape in ("P3", "C3"):
        for triple in range(2):
            for shared in product(range(3), repeat=3):
                if shape == "P3" and shared != (2, 1, 2):
                    continue
                if (shape == "C3" and max(shared) > 1) or min(shared) < triple:
                    continue
                c = [0] * 8
                c[7] = triple
                for pair, val in zip(pairs, shared):
                    c[pair] = val - triple
                degrees = (7, 6, 7) if shape == "P3" else (6, 6, 6)
                for i, degree in enumerate(degrees):
                    c[1 << i] = degree - sum(c[m] for m in (*pairs, 7) if m & (1 << i))
                c[0] = 22 - sum(c)
                if min(c) >= 0:
                    keys.add(attachment_key(shape, c))
    cases = read(root/THEORY/"three-low/cases.json")["cases"]
    assert len(cases) == len(keys) == 7
    assert keys == {attachment_key(c["low_graph"], c["attachment_counts"]) for c in cases}
    assert [c["low_graph"] for c in cases] == ["P3"]*2 + ["C3"]*5
    assert [(c["attachment_counts"][7], sum(c["attachment_counts"][m] for m in pairs))
            for c in cases[2:]] == [(0,0), (0,1), (0,2), (1,0), (0,3)]
    for c in cases:
        assert [c["exterior_masks"].count(m) for m in range(8)] == c["attachment_counts"]
    return cases


def first_cycle_key(triples):
    return min(tuple(sorted(tuple(sorted((sign*i+shift) % 6 for i in group))
                            for group in triples)) for sign in (1,-1) for shift in range(6))


def six_cycle_classes():
    keys = set()
    for groups in combinations_with_replacement(combinations(range(6),3),4):
        neighbours = [{z for z, group in enumerate(groups) if i in group} for i in range(6)]
        if all(len(n) == 2 for n in neighbours) and all(neighbours[i] != neighbours[i-1] for i in range(6)):
            keys.add(first_cycle_key(groups))
    return keys


def three_low(root):
    cases = three_low_catalogue(root)
    certs = []
    rows = read(root / PATH_COVERAGE)["certificates"]
    assert {(r["case"], r["subcase"]) for r in rows} == {(1,None), *((2,i) for i in range(1,9))}
    assert len(rows) == 9
    for r in rows:
        name = f"case-{r['case']:02d}"
        if r["subcase"] is not None:
            name += f"-subcase-{r['subcase']:02d}"
        checked = proof(root/PATHS/r["run"]/name, r, binary=r["proof_format"] == "binary")
        certs.append({"case": r["case"], "subcase": r["subcase"], "run": r["run"], **checked})
    cycles = read(root / CYCLES / "manifest.json")["cases"]
    orbit_keys = set()
    for r in cycles:
        assert r["status"] == "UNSAT"
        word = r["first_cycle"]
        groups = [tuple(i for i, m in enumerate(word) if m & (1 << z)) for z in range(4)]
        orbit_keys.add(first_cycle_key(groups))
        checked = zipped_proof(root/CYCLES/f"orbit-{r['orbit']}.zip", r)
        certs.append({"case": 3, "orbit": r["orbit"], **checked})
    assert len(cycles) == len(orbit_keys) == 10 and orbit_keys == six_cycle_classes()
    # Class 4 has two disjoint anchor groups whose degrees force different cuts.
    masks = cases[3]["exterior_masks"]
    groups = [{z for z,m in enumerate(masks) if m & (1 << i)} for i in range(3)]
    totals = [sum(3 - masks[z].bit_count() for z in group) for group in groups]
    cuts = {(min(totals[i],totals[j]), max(totals[i],totals[j])) for i,j in combinations(range(3),2)
            if groups[i].isdisjoint(groups[j]) and totals[i] != totals[j]}
    assert cuts == {(11,12)}
    check_pressure()
    fifth = triangle_five.audit(root/TRI5)
    assert fifth == {"margin": 144, "tree": 716}
    fifth_nodes = sum(len(r["certificate"]) for r in read(root/TRI5/"cases.json") if r["status"]=="tree")
    sixth = triangle_six.audit(root/TRI6)
    assert sixth == {"incidence_orbits": 14, "replayed": 14, "nodes": 68}
    first = triangle_seven.audit(root/TRI7)
    last = triangle_seven_last.audit(root/TRI7_FINAL)
    coverage = read(root/TRI7_FINAL/"combined-coverage.json")
    parent = triangle_seven_last.check_parent(root/TRI7)
    assert all(coverage[k] == v for k,v in parent.items())
    assert coverage["design"] == triangle_seven_last.DESIGN
    assert (first["excluded"], first["covered_weight"], last["tables"]) == (349, 1860, 24)
    assert coverage["class_designs_total"] == first["excluded"] + 1 == 350
    assert coverage["class_placement_weight_total"] == first["covered_weight"] + 1 == 1861
    return {"attachment_classes": len(cases), "certified_cells": len(certs), "certificates": certs,
            "lrat_additions": sum(r["lrat_additions"] for r in certs), "class4_cut": [11,12],
            "class5": {**fifth, "nodes": fifth_nodes}, "class6": sixth,
            "class7": {"first": first, "last": last, "representatives": 350, "weight": 1861}}


def one_low(root):
    # A 2-regular simple graph on eight vertices has cycle lengths 8, 3+5 or 4+4.
    # The last two violate respectively 18>16 point incidences and 16>12 pair incidences.
    partitions = [(a,8-a) for a in range(3,5)]
    assert partitions == [(3,5),(4,4)] and 3*6>16 and 16>2*comb(4,2)
    audit = cycle_outer.audit(root/EIGHT)
    independent = read(root/"eight-cycle/cobalt-full-audit.json")["independent_census"]
    bins = read(root/EIGHT/"catalogue/summary.json")["bins"]
    assert set(bins) == set(independent["bins"]) == {str(e) for e in range(17)}
    assert all(bins[e][k] == rec[k] for e,rec in independent["bins"].items()
               for k in ("labelled", "orbits"))
    assert audit["all_replayed"] and audit["all_excluded"] and audit["unresolved"] == 0
    assert audit["catalogue"] == independent["design_orbits"] == 16113
    return {"catalogue": audit["catalogue"], "labelled": independent["labelled_designs"],
            "replayed": audit["replayed"], "tree_nodes": audit["replayed_nodes"],
            "tree_sha256": audit["tree_sha256"], "cases_sha256": audit["cases_sha256"]}


def audit(root, out):
    if not __debug__:
        raise RuntimeError("Run the proof checker with Python assertions enabled")
    out.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(Path(__file__).with_name("maximum-nine-replay.md"), out/"proof.md")
    partitions = degree_partition()
    red_edges = sorted(partitions["low_count_by_edges"])
    require(red_edges == [109,110,111,112], "Incomplete degree partition")
    complete = {}
    for step, (edges, check) in enumerate(zip(red_edges, (seven_low,five_low,three_low,one_low), strict=True), 1):
        check_pressure()
        details = check(root)
        (out/f"{edges}.json").write_text(json.dumps(details, indent=2), encoding="utf8")
        complete[edges] = {k:v for k,v in details.items() if k != "certificates"}
        print("::orx:: " + json.dumps({"phase":"replay", "step":step, "of":4, "m":{
            "edge_counts_replayed":step, "lrat_proofs":sum(v["certified_cells"] for v in complete.values()
            if "certified_cells" in v)}}), flush=True)
    count = sum(r.get("certified_cells",0) for r in complete.values())
    additions = sum(r.get("lrat_additions",0) for r in complete.values())
    require((count,additions)==(78,674048), "Unexpected LRAT coverage")
    result = {"n":25, "maximum_red_degree":9, "red_page_limit":2, "blue_page_limit":9,
              "partitions":partitions, "edge_cases":complete, "lrat_proofs":count, "lrat_additions":additions,
              "tree_pivots":sum([complete[111]["class5"]["nodes"], complete[111]["class6"]["nodes"],
                  complete[111]["class7"]["first"]["nodes"], complete[111]["class7"]["last"]["pivots"],
                  complete[112]["tree_nodes"]]), "unresolved_edge_counts":[],
              "detail_sha256":{str(e):sha(out/f"{e}.json") for e in red_edges}}
    (out/"coverage.json").write_text(json.dumps(result,indent=2),encoding="utf8")
    print(json.dumps({k:v for k,v in result.items() if k in ("lrat_proofs","lrat_additions","tree_pivots",
                                                           "unresolved_edge_counts")}), flush=True)


def run():
    audit(ROOT, ROOT/"maximum-nine-audit"/os.environ["ORX_RUN_ID"])


if __name__ == "__main__":
    from exact.local_driver import restrict
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    options = parser.parse_args()
    print(restrict(memory_mib=384, minimum_mib=160), flush=True)
    audit(options.root, options.out)
