# Two cyclic blocks

The search covers every coloring of 26 labelled vertices fixed by the simultaneous translation of two ordered copies of the integers modulo 13. Any permutation of cycle type (13,13) can be relabelled in this form. This supplies a restricted-family test. The unrestricted Ramsey problem also includes graphs without this automorphism.

Number the vertices in the two blocks from 0 to 12 and from 13 to 25. Within the first block, a bit of A at index d−1 selects the two red differences ±d for 1 ≤ d ≤ 6. B does the same in the second block. Between blocks, a bit of C at j makes (i,13+(i+j mod 13)) red for all i. All other edges are blue. These 6+6+13 independent choices give exactly 33,554,432 labelled assignments for the fixed action.

The simultaneous change of coordinates i ↦ ui in the first block and i ↦ ui+t in the second sends the cross differences to uC+t and multiplies the two within-block difference sets by u. Here u ranges over all units modulo 13, and t ranges over all residues. Choose the least binary mask of each orbit of C, then allow every A and B individually. Each discarded C has a relabelling to a retained C. For each orbit, its size times the census over all A,B gives its full labelled multiplicities. The census verifies the orbit partition and total cardinality. It makes no further assumption about exchanging the blocks.

There are 6+6+13 spine orbits of size 13. For a representative spine, the program explicitly lists its 24 possible third vertices. Internal spine counts use one internal mask and the cross mask. For a cross spine, each choice of third vertex uses one internal mask and the cross mask, so the two blocks’ contributions can be added. Summing over each spine orbit gives the exact violation and excess counts. The reported best examples are checked again by enumerating all vertex triples.

## Reproduce

Python 3.10 or later suffices. From the repository root, use a fresh output directory.

```sh
python baseline.py
python -m exact.cyclic --block 13 --red 3 --blue 10 --out result26
python -m exact.lrat result26/family.cnf result26/family.lrat
python verifier.py result26/best-lex.json --red 3 --blue 10
```

The last command returns status 1 if the optimal graph still has a violation. The search has a fixed ascending enumeration order and uses no random seed. The summary gives the solver and Python versions, both lexicographic minima, multiplicities, masks, SHA-256 hashes, and the exact number of assignments covered. The command also checks all 32 parameter assignments at block size 3 for each of three book-size pairs against direct triangle counts.

## Formula and proof

The first 25 DIMACS variables are the underlying A, B, C bits in that order, low bits first. For each mask domain, an at-least-one clause requires a selector. Selecting a mask fixes all the bits of its domain. Distinct selectors within one domain are incompatible because their masks disagree on some bit.

For each representative spine and each color, auxiliary variable q(i,j) means the first i third vertices contribute at least j pages. The forward clauses propagate a previously obtained count or increment it when both sides at vertex i have the required color. Thresholds are 3 for red and 10 for blue. A final clause forbids reaching the relevant threshold when the spine has that color. If an assignment has no violated spine, setting the counters to their exact values satisfies every clause. Conversely, induction on i forces the threshold variable true for each actual violation.

The deterministic solver writes an LRAT proof for an unsatisfiable instance. It excludes invalid choices of C and one internal mask whenever the internal spines already force a contradiction. It excludes incompatible remaining full assignments using a cross spine. Finally it resolves the mask domains and derives the empty clause. The standalone checker reads only DIMACS and the positive-hint LRAT proof. Each intermediate hint must be unit under the negated learned clause and earlier propagations, and the final hint must be falsified. Standard LRAT checkers can replay the same files.
