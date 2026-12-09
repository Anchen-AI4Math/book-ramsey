"""Reconstruct and replay the direct book-only certificate for a C8 and two isolates."""

from collections import Counter
from filecmp import cmp
from itertools import combinations
import gc
import gzip
import json
import mmap
import os
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

from baseline import baseline
from exact.local_driver import check_pressure, restrict
from verification.audit_last_ten_ranges import add_lex
from verification.audit_lex_equality_closure import check_action
from verification.audit_three_ten import bounded
from verification.audit_unique_ten import verify_records
from verification.lean_lrat_ranges import RAMSEY_FILES, SOURCE, controls, execute, make_checker, sha


PRODUCER = "fb1cade5-3809-4ec7-94b6-5634ea8cf5ed"
CNF_HASH = "5b612543a28eb6f0e00677920e2d7bbac666dbd6e50115fa224a623ccb017482"
PROOF_HASH = "397772c264a28645c87963050c64963b6651e8a38dde3c62caadf4554d81df9a"
LEAN_VERSION = "4.33.1"


class NumberedClauses:
    def __init__(self, edges):
        self.variables = edges
        self.clauses = []

    def variable(self):
        self.variables += 1
        return self.variables

    def clause(self, *literals):
        self.clauses.append(literals)

    def write(self, path):
        with path.open("w", encoding="ascii", newline="\n") as dest:
            dest.write(f"p cnf {self.variables} {len(self.clauses)}\n")
            for clause in self.clauses:
                dest.write(" ".join(map(str, clause)) + " 0\n")


def permutations_and_pairs(edges, ids):
    def edge(u, v):
        return ids[min(u, v), max(u, v)]

    for u, v in combinations(range(11, 25), 2):
        yield ("outside_swap", u, v), [
            (edge(u, w), edge(v, w)) for w in range(1, 25) if w not in (u, v)]
    for isolates in (False, True):
        for start in range(8):
            for step in (-1, 1):
                p = (0, *((2, 1) if isolates else (1, 2)),
                     *(3 + (start + step*i) % 8 for i in range(8)), *range(11, 25))
                pairs = [(ids[u, v], edge(p[u], p[v])) for u, v in edges if u > 0 and v > 10]
                yield ("root_stabilizer", isolates, start, step), [(a, b) for a, b in pairs if a != b]


def reconstruct():
    vertices = range(25)
    edges = list(combinations(vertices, 2))
    ids = {pair: i for i, pair in enumerate(edges, 1)}
    f = NumberedClauses(len(edges))
    blocks = []
    first_clause, first_var = 1, len(edges) + 1

    def finish(role, *data):
        nonlocal first_clause, first_var
        blocks.append([role, data, first_clause, len(f.clauses) + 1, first_var, f.variables + 1])
        first_clause, first_var = len(f.clauses) + 1, f.variables + 1

    triangle_id = {}
    for triple in combinations(vertices, 3):
        sides = tuple(ids[pair] for pair in combinations(triple, 2))
        for color in (1, -1):
            flag = f.variable()
            triangle_id[triple, color] = flag
            signed = [color * side for side in sides]
            f.clause(*(-lit for lit in signed), flag)
            for lit in signed:
                f.clause(-flag, lit)
            finish("triangle", triple, color)
    for u, v in edges:
        for color, capacity in ((1, 2), (-1, 9)):
            third = [tuple(sorted((u, v, w))) for w in vertices if w != u and w != v]
            inputs = [triangle_id[triple, color] for triple in third]
            assert len(set(inputs)) == 23
            bounded(f, inputs, capacity)
            finish("page", u, v, color, capacity, inputs)

    # A connected cycle on 3..10 and its two isolated vertices 1,2.
    ring = {tuple(sorted((3+i, 3+(i+1) % 8))) for i in range(8)}
    fixed_pairs = [(p, p in ring) for p in combinations(range(1, 11), 2)]
    fixed_pairs.extend([((0, v), v <= 10) for v in range(1, 25)])
    fixed = {}
    for pair, red in fixed_pairs:
        idx = ids[pair]
        fixed[idx] = red
        f.clause(idx if red else -idx)
        finish("unit", pair, red)
    assert (len(fixed), sum(fixed.values())) == (69, 18)

    checks = []
    for action, pairs in permutations_and_pairs(edges, ids):
        checks.append(check_action(action, pairs, edges, ids, fixed))
        add_lex(f, pairs)
        finish("lex", action, pairs)
    comparisons = sum((Counter(c["counts"]) for c in checks), Counter())
    rejected = sum(c["deletion_control"] is not None for c in checks)
    kinds = Counter(b[0] for b in blocks)
    assert kinds == {"triangle": 4600, "page": 600, "unit": 69, "lex": 123}
    assert (sum(comparisons.values()), comparisons["retained"], rejected) == (36900, 5586, 91)
    assert (len(f.clauses), f.variables) == (165183, 71864)
    return f, blocks, dict(blocks=dict(kinds), fixed_red=18, fixed_blue=51,
                          degrees_of_nonroot_vertices_assumed=[],
                          comparisons=dict(comparisons), rejected_lex_deletions=rejected)


def page_controls():
    checks = 0
    for word in range(1024):
        edges = list(combinations(range(5), 2))
        colors = {e: bool(word & (1 << k)) for k, e in enumerate(edges)}
        pages = Counter()
        for triple in combinations(range(5), 3):
            sides = list(combinations(triple, 2))
            for color in (False, True):
                if all(colors[e] == color for e in sides):
                    pages.update((e, color) for e in sides)
        for e in edges:
            u, v = e
            for color in (False, True):
                direct = sum(colors[tuple(sorted((u, w)))] == color and
                             colors[tuple(sorted((v, w)))] == color
                             for w in range(5) if w not in e) if colors[e] == color else 0
                assert direct == pages[e, color]
                checks += 1
    assert checks == 20480
    # Give true auxiliary bits exactly to reached thresholds in each prefix.
    # At 25 vertices a forbidden third red or tenth blue page must falsify a clause.
    cases = []
    for cap in (2, 9):
        f = NumberedClauses(23)
        bounded(f, list(range(1, 24)), cap)
        for positions in (range(1, cap+1), range(24-cap, 24),
                          range(1, cap+2), range(23-cap, 24)):
            active = set(positions)
            assignment = set(active)
            aux, count = 23, 0
            for i in range(1, 23):
                count += i in active
                for j in range(1, min(i, cap)+1):
                    aux += 1
                    if j <= count:
                        assignment.add(aux)
            assert aux == f.variables
            satisfied = all(any((abs(lit) in assignment) == (lit > 0) for lit in c)
                            for c in f.clauses)
            assert satisfied == (len(active) <= cap)
            cases.append([cap, min(active), max(active), satisfied])
    return dict(five_vertex_spine_colors=checks, boundary_controls=cases)


def progress(phase, step, of, **metrics):
    print("::orx:: " + json.dumps(dict(phase=phase, step=step, of=of, m=metrics)), flush=True)


def run():
    if not __debug__:
        raise RuntimeError("The audit requires enabled Python assertions")
    # The board reserves a single local slot when the dual-job share is too small.
    limits = restrict(1120, 650, concurrent_jobs=1)
    archive = RAMSEY_FILES/"direct-book-only-c8"/PRODUCER/"profile-02"
    out = RAMSEY_FILES/"direct-c8-independent"/os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    copyfile(Path(__file__), out/"audit_direct_c8.py")
    copyfile(SOURCE, out/SOURCE.name)
    copyfile(Path(__file__).with_name("direct-c8-bridge.md"), out/"direct-c8-bridge.md")
    report = dict(producer=PRODUCER, limits=limits)
    print("Local limits", json.dumps(limits), flush=True)
    progress("formula", 0, 1)
    report["baseline"] = baseline()
    report["page_controls"] = page_controls()
    with TemporaryDirectory() as temp:
        tmp = Path(temp)
        f, blocks, report["semantics"] = reconstruct()
        rebuilt = tmp/"regenerated.cnf"
        f.write(rebuilt)
        original, proof = archive/"formula.cnf", archive/"proof.lrat"
        assert cmp(original, rebuilt, shallow=False) and sha(rebuilt) == CNF_HASH
        assert sha(proof) == PROOF_HASH and proof.stat().st_size == 50642295
        report.update(cnf_sha256=CNF_HASH, proof_sha256=PROOF_HASH, proof_bytes=proof.stat().st_size,
                      variables=f.variables, clauses=len(f.clauses), cnf_bytes=rebuilt.stat().st_size)
        with (out/"numbered-blocks.json.gz").open("wb") as dest:
            with gzip.GzipFile(filename="", fileobj=dest, mode="wb", mtime=0) as zipped:
                zipped.write(json.dumps(blocks, separators=(",", ":")).encode("ascii"))
        report["numbered_blocks_sha256"] = sha(out/"numbered-blocks.json.gz")
        del blocks
        (out/"formula-audit.json").write_text(json.dumps(report, indent=2), encoding="utf8")
        print("Reconstructed formula", report["variables"], report["clauses"], report["semantics"],
              "page controls", report["page_controls"]["five_vertex_spine_colors"], flush=True)
        progress("formula", 1, 1, checked_clauses=len(f.clauses), checked_actions=123)
        progress("replay", 0, 2)
        with proof.open("rb") as src, mmap.mmap(src.fileno(), 0, access=mmap.ACCESS_READ) as raw:
            independent = verify_records(f, raw)
        assert independent == dict(steps=200881, empty=1, clauses=165183)
        del f
        gc.collect()
        report["python_replay"] = independent
        (out/"python-replay.json").write_text(json.dumps(independent, indent=2), encoding="utf8")
        print("Independent indexed RUP", independent, flush=True)
        progress("replay", 1, 2, successful_replays=1, empty_per_replay=1, additions_per_replay=200881)
        toolchain = Path(os.environ.get("ELAN_HOME", Path.home()/".elan"))/"toolchains"
        suffix = ".exe" if os.name == "nt" else ""
        lean = toolchain/f"leanprover--lean4---v{LEAN_VERSION}"/"bin"/("lean"+suffix)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
        checker, report["lean_build"] = make_checker(lean, tmp, out, env, required_version=LEAN_VERSION)
        report["lean_controls"] = controls(tmp, checker, env)
        back = tmp/"round-trip.cnf"
        rc, result, seconds, free = execute([checker, rebuilt, proof, back], env, timeout=120)
        assert rc == 0 and result == "LRAT_RESULT true 71864 165183 200881 1", (rc, result)
        assert cmp(rebuilt, back, shallow=False)
        report["lean_native"] = dict(result=result, seconds=seconds, minimum_available_mib=free,
                                     round_trip_sha256=sha(back))
        check_pressure()
    report["closed_kernel_theorem_for_concrete_proof"] = False
    manifest = out/"report.json"
    manifest.write_text(json.dumps(report, indent=2), encoding="utf8")
    print("Platform Lean runtime", result, "independent RUP agrees, report SHA-256", sha(manifest),
          flush=True)
    progress("replay", 2, 2, successful_replays=2, empty_per_replay=1, additions_per_replay=200881)


if __name__ == "__main__":
    run()
