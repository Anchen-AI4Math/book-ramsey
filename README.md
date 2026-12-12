# R(B₃, B₁₀) = 25 · Lean proof for review

This standalone snapshot contains the Lean sources needed for the theorem and its checks. The target for Leaps in Bounds is **Review.bookUpper** in [Solution.lean](Solution.lean). Its type expands UpperBound 3 10 25 using only Mathlib. A book needs a spine and distinct common neighbours. Edges among the pages are unrestricted. [StatementMatch.lean](StatementMatch.lean) proves both matches by Iff.rfl. The statement file corresponds to [the platform definition](https://github.com/daniel-munro/leaps-in-bounds/blob/23affb42e8931919f3fd8fb55c8f5c6eae10157e/formal/LeapsInBounds/Statements/BookRamsey.lean), Git blob 2193ea36bccd9a0f6f19aebd678a397e978b5004.

[RamseyExact.lean](RamseyExact.lean) proves BookRamsey.ramsey_3_10 without hypotheses. The internal Ramsey number is the infimum over forcing orders for symmetric loopless Boolean colourings. [TenDesigns.lean](TenDesigns.lean) bridges to simple graphs. The independent formulation in [Challenge.lean](Challenge.lean) asks for the upper statement on 25 and a simultaneous avoidance witness on 24. It imports only Mathlib. Its two holes belong exclusively to the specification. Solution does not import Challenge.

## Reproduce

On Linux use elan, Python 3.10+, Git and GNU timeout. Review sources before running in an isolated environment. Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. From this directory in a clean checkout run

```sh
lake exe cache get
bash verify.sh
```

The default Lake target alone is insufficient. The scheduler builds 1,128 local modules including the audit, with per-module and overall timeouts. Start with 6 workers and allow 96–128 GiB RAM and at least a day as a planning provision. Neither the total time nor aggregate peak is established. Individual children have exceeded 13 GiB. Reduce REPLAY_JOBS for smaller hosts. REPLAY_BUDGET is a scheduling weight, not a memory limit. To resume, rerun the same command retaining .lake/replay and .lake/build together under unchanged inputs. Never resume untrusted checkpoints.

## Compact proof for 109 edges

In each of the 19 cells Lean constructs the formula directly from the graph tables. After tracing the conflict backwards and trimming unused reasons, 2,668 of 23,850 RUP additions suffice. [Compact.lean](LeapsInBounds/Proofs/SevenLow/Compact.lean) decodes 52,756 hint indices. Acceptance requires the existing bit checker on the generated formula. The decoder only proposes steps. The proof of graph coverage is still needed. [Compact109Rejects](Compact109Rejects.lean) checks two invalid traces.

## Compact proof for 111 and 112 edges

For 111 edges, the triangle subcase covers 766 layouts. The 709 Duel layouts use dictionary-coded trees and 57 Cohort layouts reconstruct propagation sequences. Fourteen orbit proofs rebuild masks and cuts. The proof checks the reconstructed witnesses, including each required child. The path subcase is unchanged.

For 112 edges, Lean rebuilds the index from 828 residual rows. The ordered index has 16,113 keys in 64 blocks and 63 separators. The certificate tree and the coverage of the index are checked separately. Neither the hint dictionary nor the heuristic choice of pivots is trusted.

From this directory run `python3 measure109.py`, `python3 measure111.py` and `python3 measure112.py`. The local import closure of RamseyExact, counting each LF-normalized file once, has 1,127 files and 10,430,364 bytes. The [previous release](https://github.com/Anchen-AI4Math/book-ramsey/tree/068ff6645bf2dc1f4b52623711766e7d8211fe8a) had 30,509,276 bytes. These figures describe source size only.

## Scope of the reported check

On 2026-12-13 an AI agent working for Anchen0823 reran the final checks **incrementally** on Linux aarch64 using existing compiled imports. Both roots passed leanchecker. [Check.lean](Check.lean) matched the separate Challenge and Solution statements and visited 101,598 constants. [ExactDependencies.lean](ExactDependencies.lean) reached 101,646 constants from the numeric theorem, including all 278 required declarations. Both audits found only propext, Classical.choice and Quot.sound. The negative tests also passed. This author-side procedure trusts the imported binaries and shared constant names. No fresh 4.33.1 cold build, independent certification or registry acceptance is claimed.

For an independent comparison, review the Mathlib statements and Lake configuration first in a separate clean checkout. [comparator.json](comparator.json) targets both bounds with no definition holes. The standalone Comparator v4.33.0 and its locked lean4export are candidates for rebuilding under 4.33.1. Compatibility and resource requirements remain untested. Do not present this configuration as the author checker.

## Licence

Original project sources and verification scripts are provided under [Apache-2.0](LICENSE). Third-party code retains its notices and terms, including the Leaps in Bounds MIT licence and the native-trust Apache-2.0 licence. The preprint is a separate work.

## Argument and provenance

Avoidance gives red and blue page caps 2 and 9. Degree reductions and six long-cycle cases eliminate maximum degree at least ten. In the remaining case degrees are eight or nine. The edge counts are 109 (19 checked CNF cells), 110 (five residual two-pivot designs), 111 (triangle and path quotients) and 112 (indexed local checks). Coverage and the implications from avoiding graphs are part of the Lean proof. Integer cuts and weighted certificates are checked within Lean. An LP solver is not a trusted oracle.

The result was stated in Yuxuan Xu, [The exact book Ramsey number R(B3, B10) = 25, v1](https://doi.org/10.5281/zenodo.25012802). The Lean proof uses different finite reductions from the archived computational argument. AI agents contributed to discovery, search, certificates, formalization, debugging, checks and documentation. The lower witness is [himin397's published construction](https://github.com/daniel-munro/leaps-in-bounds/blob/23affb42e8931919f3fd8fb55c8f5c6eae10157e/certificates/book-ramsey/book-ramsey-3-10-lower-25.yml). See the [v1 disclosure](https://github.com/Anchen-AI4Math/book-ramsey/blob/e4cb3dd4340119f975ae16d3178c5628efdf7042/publication/v1/ai-assistance.md).

We use the platform statement and weighted-triangle library, including its deficit identity. See [BookRamseyWeighted](LeapsInBounds/Proofs/BookRamseyWeighted.lean) for the method's origins, [MIT notice](LeapsInBounds/LICENSE) and [native-trust provenance and modifications](LeapsInBounds/Vendor/NativeTrust/NOTICE.md). Ruslan Varfolomeev's public work on book bounds and degree histograms informed the investigation. His [upper bound 26](https://github.com/daniel-munro/leaps-in-bounds/blob/23affb42e8931919f3fd8fb55c8f5c6eae10157e/certificates/book-ramsey/book-ramsey-3-10-upper-26.yml) is a separate result. No endorsement is implied.
