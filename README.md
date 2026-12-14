# R(B₃, B₁₀) = 25 · Leaps in Bounds replay

[Upper and lower bounds](LeapsInBounds/Proofs/Book310/Solution.lean) · [Exact value](LeapsInBounds/Proofs/Book310/RamseyExact.lean) · [Requests and controls](replays/book-ramsey-3-10.json) · [Reproduction script](replays/check.py)

For any graph on 25 vertices, the graph contains a book with three pages or its complement contains one with ten pages. The 24-vertex witness gives the matching lower bound. The two statements in the solution use only Mathlib vocabulary.

## Reproduce the native check

Start with a fresh LF checkout of the exact commit cited by the certificate on a Linux host with elan, Python 3, Git and GNU timeout. Use an isolated environment for third-party code. From the directory containing `lean-toolchain` run

```bash
set -eo pipefail
lake exe cache get
python3 -B replays/check.py 2>&1 | tee replay.log
```

The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [included checker](replays/check_lean.lean) is an unchanged copy of [Daniel Munro's checker](https://github.com/daniel-munro/leaps-in-bounds/blob/08b56cc03341816eb268e1358915c17fce95bf9b/scripts/check_lean.lean) under the [MIT licence](LeapsInBounds/LICENSE). The [trusted statement](LeapsInBounds/Statements/BookRamsey.lean) matches [the same upstream revision](https://github.com/daniel-munro/leaps-in-bounds/blob/08b56cc03341816eb268e1358915c17fce95bf9b/formal/LeapsInBounds/Statements/BookRamsey.lean). Compare both files and inspect the requests before running. The [input manifest](replays/inputs.sha256) lists the Lean sources, pinned build inputs, checker and request used for the replay.

The central commands are

```bash
LEAN_NUM_THREADS=12 lake build +LeapsInBounds.Proofs.Book310.Solution:olean
LEAN_NUM_THREADS=8 lake env lean -s65536 --run replays/check_lean.lean replays/book-ramsey-3-10.json
```

The wrapper allows six hours for the build and 48 hours for kernel replay. Use `--replay-seconds N` to adjust the latter. The replay is mostly serial. Allow memory headroom above the measurements below, especially for a parallel cold build. Lake can reuse completed modules after an interruption in a trusted checkout. Kernel replay restarts at the beginning. The wrapper also [lists the actual imports](replays/modules.lean) and compares the local module names to the source tree. The only local module outside the replay prefix is the platform's BookRamsey statement. The other 1,127 local modules, including the LRAT reader, are under `LeapsInBounds.Proofs`.

### Author run on 13–14 December 2026

Codex ran the upstream checker for Anchen0823 on Linux AArch64 at [935baf8](https://github.com/Anchen-AI4Math/book-ramsey/tree/935baf8e75008003b4879c44b7f97808bcccb40d). The [run log](replays/author-run.txt) records local times in UTC+8. The incremental build took 157.682 s and reused outputs from the clean 4.36.0 project build linked below. Full kernel replay took **79,241.394 s** (22 h 00 min 41 s) and exited with status 0. The largest child RSS was 24,562,216 KiB. Sampled cgroup memory peaked at 36,075,114,496 bytes during replay and includes cache.

The [raw checker output](replays/author-result.json) contains only the two expected type mismatches. Both bounds at 25 passed. The original six-hour timer was disabled during this run without restarting Lean. This checkout increases the default replay limit and adds the results. All 1,139 inputs, including the proof, checker and request, are unchanged. SHA-256 of the input manifest is `97906f64d383343aaae902aaa9ed6fc3639ea021e642fbbd0e54f0536a03c74a`.

### Read the result

The checker prints a JSON map of failures. Inspect the map even when its exit status is zero. The driver requires exactly the two intentional statement mismatches below. It rejects a missing negative control, a failure of either positive test or any other error.

| Request | Submitted theorem | Expected result |
|---|---|---|
| UpperBound 3 10 25 | Review.bookUpper | Accepted |
| LowerBound 3 10 25 | Review.bookLower | Accepted |
| UpperBound 3 10 24 | Review.bookUpper | Rejected on type |
| LowerBound 3 10 26 | Review.bookLower | Rejected on type |

The checker replays declarations through the Lean kernel, compares types against the platform definitions and checks reachable axioms. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. To inspect the two definitional equalities and the numeric theorem separately, run

```bash
lake env lean StatementMatch.lean
lake env lean AuditRamseyExact.lean
lake env lean --run ExactDependencies.lean
```

[Challenge.lean](Challenge.lean) is a separate specification and is outside the solution imports. The native checker uses the trusted upstream definitions directly. This package supports author-side attestation. Independent review and platform verification are separate decisions.

## Relationship to the other proof versions

This branch moves thirteen local modules of [the compact Lean 4.36.0 proof](https://github.com/Anchen-AI4Math/book-ramsey/tree/16ef84dd95b4cbc7cc7a1843e0a4fbdca74ca4f3) under the replay prefix. The Lean changes are confined to module paths, import statements and the corresponding module names in two audit programs. The statements and proof terms in the sources are unchanged. The [Lean 4.33.1 compact version](https://github.com/Anchen-AI4Math/book-ramsey/tree/b2cd642646c5e1f86819aacd60e81bf506b7e814) remains available.

The 111-edge triangle proof reconstructs cuts, trees and orbit witnesses for the same 766 layouts. For 112 edges, Lean regenerates the sorted index from 828 rows and checks the resulting certificate tree. The [published v2 paper](https://doi.org/10.5281/zenodo.25126662) cites the earlier 109-only compression.

The [first preflight](https://github.com/Anchen-AI4Math/book-ramsey/actions/runs/48981304260) reported three build failures. Lean 4.36 packs CNF clauses. The adapter now reads their literal lists, the graph construction builds clauses with `ofLiterals`, and the evaluation lemma is proved by clause induction. Three strong induction cases use the new branch name. The target statements and permitted axioms are unchanged. The [second Palomar preflight](https://github.com/Anchen-AI4Math/book-ramsey/actions/runs/49063866287) exhausted memory during the solution build, before verification. The native author check above is separate.

## Mathematical account

A book consists of an edge with a prescribed number of common neighbours, with no restriction on edges among the pages. For the lower bound use the published graph on 24 vertices. Its red edges have at most one common red neighbour and its blue edges at most nine common blue neighbours. For the upper bound represent the red graph by a symmetric binary matrix with zero diagonal. Under avoidance, red and blue spines have at most two and nine pages. The global deficit identity, degree bounds and the path or cycle components of a red neighbourhood eliminate maximum degree above ten. Six residual long-cycle profiles exclude degree ten.

The remaining degrees are eight and nine. The handshake identity makes the number of degree-eight vertices 225 minus twice the edge count. A pair budget leaves 109–112 red edges. For 109 edges, the graph assignment satisfies one of nineteen formulas. The same graph tables generate the clauses refuted by checked RUP steps. For 112 edges the proof covers both index ranges in the residual row systems. For 110 and 111, partition high vertices by their sets of low neighbours. Intersections of two pivot rows give four class sizes in each part and permit simultaneous relabelling. Weighted row capacities close five residual 110 designs. The two 111 designs use a triangle block cover and marked path tables. Integer cuts give lower bounds on individual admissible columns whose sum exceeds the capacity bound for all seven. The solver only proposes coefficients.

The upper bound and the order-24 witness together determine the least forcing order by restriction to smaller vertex sets. The independent formulation needs no private definitions or numerical search assumptions. The main contribution relative to the existing verified lower bound and the order-26 bound is the exclusion at 25. This is a formalization of a result already stated in the author's computational preprint.

Ruslan Varfolomeev's [histogram method](https://github.com/daniel-munro/leaps-in-bounds/pull/392) prompted reconsideration of the low-degree sampling cases. At order 25, a vertex of degree at most six has at least 18 blue neighbours. Each of those vertices has at least eight red neighbours within that set. A local triangle versus triangle-free argument gives the needed obstruction without importing the histogram search.

Original project sources and verification scripts are provided under [Apache-2.0](LICENSE). Third-party code retains its notices and terms, including the Leaps in Bounds MIT licence and the native-trust Apache-2.0 licence. The preprint is a separate work.

The result was stated in Yuxuan Xu, [The exact book Ramsey number R(B3, B10) = 25, v1](https://doi.org/10.5281/zenodo.25012802). The Lean proof uses different finite reductions from the archived computational argument. AI agents contributed to discovery, search, certificates, formalization, debugging, checks and documentation. The lower witness is [himin397's published construction](https://github.com/daniel-munro/leaps-in-bounds/blob/23affb42e8931919f3fd8fb55c8f5c6eae10157e/certificates/book-ramsey/book-ramsey-3-10-lower-25.yml). See the [v1 disclosure](https://github.com/Anchen-AI4Math/book-ramsey/blob/e4cb3dd4340119f975ae16d3178c5628efdf7042/publication/v1/ai-assistance.md).

We use the platform statement and weighted-triangle library, including its deficit identity. See [BookRamseyWeighted](LeapsInBounds/Proofs/BookRamseyWeighted.lean) for the method's origins, [MIT notice](LeapsInBounds/LICENSE) and [native-trust provenance and modifications](LeapsInBounds/Proofs/Book310/NativeTrust/NOTICE.md). Ruslan Varfolomeev's public work on book bounds and degree histograms informed the investigation. His [upper bound 26](https://github.com/daniel-munro/leaps-in-bounds/blob/23affb42e8931919f3fd8fb55c8f5c6eae10157e/certificates/book-ramsey/book-ramsey-3-10-upper-26.yml) is a separate result. No endorsement is implied.
