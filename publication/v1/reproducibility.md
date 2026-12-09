# Reproducing the computational proof

The order-25 verification uses `order25-evidence.zip` (254,362,468 bytes), generated at source revision `a8fd1b0`. Its SHA-256 is

```text
7f6294c9e2c3ef6b21c82b8e2aaac8c21569958962fb7ba6eb417e7abf957ca5
```

Download the [proof archive](https://github.com/Anchen-AI4Math/book-ramsey/releases/download/v1-proof-data/order25-evidence.zip) and check its digest before extraction. The project copy is indexed by `order25-reproduction/17256800-644d-47f6-a634-a761c9b3ffe5` in the artifacts directory. The archive contains 684 indexed files, including the certificates and the checker sources, plus `inventory.json`. It expands to approximately 446 MB. The small supplement in this V1 directory binds the nineteen 111-edge SAT leaves to reconstructed formulas.

## Verify the order-25 evidence

Use CPython 3.11 or later with assertions enabled and a C++17 compiler discoverable as `g++` or `clang++`. The compiler is used by the triangle class 7 tree checker. The proof replay uses Python's standard library and runs offline. Verification uses no SAT solver. The original SAT leaf generation used single-threaded CaDiCaL 2.1.2 for the runs with version records. Seed, search budgets and solver command lines are recorded where available in the individual run manifests. The proof check depends on the stored formula and proof bytes.

From the repository root, with the evidence archive at `/path/to/order25-evidence.zip`, run

```sh
python publication/v1/check_witness.py
python publication/v1/rebuild_111_cnfs.py /path/to/order25-evidence.zip
python -m zipfile -e /path/to/order25-evidence.zip order25-evidence
cd order25-evidence
python replay.py all
```

Use a fresh extraction directory and keep `rebuild-111/` beside the supplement script. On Windows, replace the example archive argument with the path to the downloaded ZIP. The ZIP checksum can also be obtained before extraction with `sha256sum order25-evidence.zip` or PowerShell's `Get-FileHash order25-evidence.zip -Algorithm SHA256`. Keep the source snapshots and proof files in binary-preserving archives to preserve line endings.

The replay entry checks available memory and CPU affinity, reserves 2 GiB for the system and uses one logical CPU. Its memory limit is capped at 600 MiB. Allow several minutes. A historical full replay from a fresh directory used a 581 MiB limit and finished with exit status 0 in about 4 min 25 s including the wrapper and extraction. The limit is a resource setting. The historical logs do not give peak memory or individual stage times. The stage commands below can also be run separately in order, so a stopped replay can resume from the first unverified stage.

| Command | Acceptance condition |
| --- | --- |
| `python replay.py hashes` | All 684 indexed lengths and digests match. |
| `python replay.py witness` | A 24-vertex colouring passes both page caps. The red-page histogram is 12 spines with zero and 96 with one. The blue-page histogram is 72 spines with eight and 96 with nine. |
| `python replay.py degree` | All 232 degree-12 and 156 degree-11 root types are excluded. Recompute the profiles for degrees 9 and 10. Check the rooted integer certificates for minimum degrees 3 through 6 and the auxiliary minimum-degree-10 certificate. Combine these checks with the degree inequalities in the proof. |
| `python replay.py nine` | Replay 78 LRAT refutations with 674,048 additions and check 312,223 tree nodes or pivots across edge counts 109–112. The report must have an empty unresolved list. |
| `python replay.py roots` | Reconstruct 106 degree-10 root types. Integer inequalities exclude 98 and 154 anchor representatives exclude three further types. Four reconstructed formulas have LRAT refutations with 301,418 additions. The unique surviving root shape is `P1 P1 C8`. |
| `python replay.py ten` | Regenerate all six interval formulas and replay binary LRAT certificates with a total of 898,146 additions. The union of intervals is exactly 1–25 and `open_counts` is empty. The independent checker in this stage separately regenerates the middle two intervals and checks their 292,287 additions. |

The archive's replay uses inputs under `source/` and `evidence/`. The source revisions in its inventory are fixed.

| Snapshot | Git revision |
| --- | --- |
| Degree and witness | `09358fc74ac406fa5170679dc9298ba1522bcd1b` |
| Maximum degree nine | `93bf9382e3997ec57fc4bf614ddbebf234697200` |
| Degree-ten roots | `a49dd5134ba9ff8b1f99c2f8f9cde7dc36bdb75a` |
| Six degree-ten intervals | `1bf598f074cf528fe2543c73a58e939eb0a5c2f6` |
| Independent interval checker | `5435234e6dbb903aa18d9f755cddffaae1a34640` |
| Supplement, path formulas | `c353115a7085269002d7a775a59d669f29faf2df` |
| Supplement, six-cycle formulas | `a51b250ea1f5d641fe33d8b45d11c161fcd83d07` |

## Connect the certificates to the cases

The supplementary command regenerates all nine path and ten six-cycle formulas for the 111-edge case. It checks the coverage index and compares each regenerated DIMACS digest to the corresponding archived CNF and proof pair. The path generator at `c353115` reproduces even the earlier leaves using their saved `forbid_k4`, split index and `path_symmetry` settings. [Path options](rebuild-111/path-options.json)

The historical unified replay already regenerates the 109-edge and 110-edge formulas and checks the LRAT steps for all the 109-, 110- and 111-edge SAT leaves. At 111 edges it loads the archived formulas by digest. The supplement checks formula provenance at that interface. For the tree cases, the replay also validates case identity, coverage, and tree-refutation data. For instance, the 112-edge stage checks all 16,113 representatives and compares their 17 multiplicity bins to a separate census. The mathematical reductions and the surviving-graph-to-formula implication determine which leaves are needed. The checkers confirm the finite contradictions.

For the degree-10 root cases, the two preliminary attempts on `P1 P1 C8` ended UNKNOWN. The subsequent split covers every possible degree-10 count. The first attempt at the combined interval `[10,15]` also ended UNKNOWN at its deadline. The verified leaves `[10,12]` and `[13,15]` supply that interval's coverage. The early unrestricted order-25 SAT attempt was likewise UNKNOWN at its conflict limit. Each of these historical outcomes is retained in the computation record. [Computational results](computational-results.csv)

The trusted computational components are the source-level encodings of the proved reductions, the finite catalogue and tree checkers, and the DIMACS and LRAT parsers and checkers. The positive-hint LRAT checker verifies the propagation hints of each addition, tracks deletions, and requires a verified empty clause. For each accepted refutation the underlying SAT solver's unverified verdict is dispensed with by checking the emitted proof. SHA-256 identifies bytes for reruns and does not establish logical validity. The proof also uses integer inequalities checked by direct arithmetic on the admissible cases. A complete formalization in Lean is currently under development and is not claimed as part of the present computational proof.

## Evidence index and measurements

In [the CSV](computational-results.csv), an `archive:` path starts at the extracted ZIP root, an `artifacts:` path starts at the project artifacts directory, and a `repo:` path starts at the repository root. Directory entries contain the case data or proof pair. The original run identifiers and full snapshot revisions are available through the ZIP's inventory. Important indexes inside the ZIP include

- `evidence/maximum-nine-audit/29f979ab-84fc-4aaf-b0b4-099c5cbdbc73/coverage.json` and the corresponding edge-count detail files, for the four maximum-degree-nine branches.
- `evidence/theory-certificates/three-low-sat/32d7a342-a23a-41e5-b264-bde2f1f84596/path-coverage.json` and `evidence/theory-certificates/three-low-cycles/ce90a628-a1b9-42a5-8326-84f108415bc0/manifest.json`, for the 111-edge SAT leaf pairs.
- `evidence/theory-certificates/flexible-root-audit/51fe3b84-7eea-4703-98f9-5ae91ee5df15/audit.json`, for the root-shape audit and the original CNF identifiers.
- `evidence/theory-certificates/all-ten-pages/59f5abab-1292-4203-bcf5-0346389799bf/combined-coverage.json`, for the six degree-ten intervals and their CNF/LRAT digests.
- `evidence/theory-certificates/final-ten-range-audit/c43077b2-d652-4ca2-bab6-50e84e1c6363/audit.json`, for the independent check of `[10,12]` and `[13,15]`.

Elapsed durations are labelled by scope. Historical run wall time can include initialization, I/O, controls, search and proof checking. Solver invocation durations are elapsed wall times as recorded by the leaf runners. A blank measurement means unavailable or inapplicable. LRAT additions, certificate-tree nodes and census counts measure different objects and should not be pooled. Solver search-node counts and peak memory were not measured for the reported runs.

The historical full-archive output is recorded in `order25-reproduction/f2697a6c-4bd0-46de-a6a3-3ce71c62f669/console.log`, with receipt `result.json`. That run replayed the exact digest given above. The archive creation run stopped during replay to release its compute slot. Its output ZIP survived and was the input to the separate complete replay. An earlier package with a different digest is superseded.

For V1, the independent local checks ran on Windows 11 build 26300 with CPython 3.14.7, an Intel Core i7-13650HX (20 logical CPUs) and 16 GiB installed RAM. The 111-edge supplement took 3.482 s with a 320 MiB memory limit on one logical CPU. A separate check streamed the ZIP and every indexed member, independently counted the witness pages, and verified the order-26 integer certificate and the separate cyclic-family LRAT. Peak memory was not instrumented. This audit reused the historical full replay for the complete order-25 proof streams.

## Independent order-26 result

From the repository root, run

```sh
python verification/check_dual.py certificates/order26.json
```

The check uses 104 positive integer weights, enumerates all 32,768 labelled six-vertex graphs, and obtains 156 isomorphism classes with minimum weighted orbit sum 1,039,925,848. The sampling and averaging argument in the accompanying proof turns this finite integer check into an unrestricted upper bound at order 26. It is independent corroboration. The exact-value claim uses the witness at order 24 and the exclusion at order 25. [Integer certificate](../../certificates/order26.json) [Proof](../../results/proof.md) [Checker](../../verification/check_dual.py)

Run `dbd22f62-d560-4bae-a9ab-722375dfc100` addressed the narrower family invariant under simultaneous translation of two blocks of length 13. Its archive `exact-two-block-26/dbd22f62-d560-4bae-a9ab-722375dfc100/` contains the family CNF, LRAT and census summary. To verify the stored refutation, run `python -m exact.lrat /path/to/family.cnf /path/to/family.lrat` from the repository root. The expected LRAT count is 5,259. The census covered 33,554,432 labelled assignments in that family. [Family encoding](../../exact/README.md)

## Additional catalogue check and manuscript build

From the repository root, run `python publication/v1/rebuild_class7.py class7.json`. Compare its parsed JSON with `evidence/three-low-triangle-seven/8d675e40-568c-47b7-8c19-7444fa62869c/catalogue.json` inside the proof ZIP. The standalone archived generator yields 350 representatives with total orbit weight 1,861. The V1 audit compared every entry. The generator is the original preserved program, separate from the row-tree checker.

Use Tectonic 0.15.0 to build the manuscript with `tectonic publication/v1/paper.tex`. This runs BibTeX and resolves cross-references. The offline kit includes the compiled PDF; verification of the mathematics needs no TeX installation. The ZIP at the kit root is the input for the commands above. The historical full replay log and result are under `review-logs/`.
