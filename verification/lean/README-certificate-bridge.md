# Importing the Ramsey CNF certificate lemmas

`BookRamseyCertificate.lean` uses the platform's Lean 4.33.1 and its standard library. Import
`BookRamseyCertificate` and open `LeapsInBounds.BookRamsey.Certificate`.

- `sat_iff_clauses` accepts proofs for individual clauses under one assignment.
- `excludes_of_lrat` combines a model construction from a hypothesis with a
  proof of `LRAT.check p f = true` for the same formula.
- `excludes_cover` allows each branch to choose its own labelling and
  auxiliary assignment. It takes a cover and a checked proof for each branch.
- `degreeTen_partition` assigns each integer from 1 through 25 to exactly
  one of the closed intervals 1–4, 5–9, 10–12, 13–15, 16–20 and 21–25.
- `excludes_degreeTen` assembles these lemmas. Its graph argument must describe
  the coloring under the maximum-red-degree-ten hypothesis. Supply the bounds
  on the count of degree-ten vertices (including the root), the coloring to
  clauses implication for each applicable leaf, and the six check equalities.

The imported control module proves the standard checker accepts two opposing
unit clauses and rejects the same certificate on a satisfiable formula. It
also proves rejection of a one-hint empty-clause claim on the four possible
binary clauses over two variables, where no initial unit exists. The three Boolean
equalities use kernel reduction. The degree-ten assembly is conditional on the
six assertions about the actual archived files and the graph-to-formula proof.
The existing native replay receipts identify the concrete inputs and outputs.

From an empty directory containing both Lean source files, use the following
commands with the Lean 4.33.1 toolchain on the executable path and this
directory on `LEAN_PATH`.

```shell
lean -j1 -R . -o BookRamseyCertificate.olean BookRamseyCertificate.lean
lean -j1 -R . -o BookRamseyCertificateChecks.olean BookRamseyCertificateChecks.lean
leanchecker --verbose BookRamseyCertificate
leanchecker --verbose BookRamseyCertificateChecks
```

The second compiler invocation imports the first module. Each final command
rechecks the named module's declarations using the Lean kernel and the
installed imports. The experiment records source and compiled hashes, theorem
axioms, and both checker logs in its manifest and adjacent files.
