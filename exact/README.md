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

## General 25-vertex instance

Generate a DIMACS file or run an installed single-threaded CaDiCaL with ASCII LRAT logging. The local runner retains the formula, solver trace, log, result manifest and any satisfying edge list. An interrupted or conflict-limited trace gives no exclusion.

```sh
python -m exact.general --n 25 --red 3 --blue 10 --out general25.cnf
python -m exact.cadical --self-test
python -m exact.cadical --out result25 --seconds 150 --conflicts 30000 --seed 20261209
```

The first 300 variables encode all unordered edges in lexicographic endpoint order. Each triple has one indicator equivalent to its three edges being red and one for blue. For every edge, a forward sequential counter limits its incident red triangle indicators to 2 and its blue indicators to 9. This correctly counts pages in the color of the spine, since the indicator includes the spine's own color. A permitted coloring extends by using the actual triangle truth values and prefix counts.

For each transposition u<v, compare their two adjacency rows, omitting columns u and v and reading the others in ascending order. Require the u row to be lexicographically at least the v row. Take a labelling that maximizes the upper triangular adjacency bits read row by row. For the first third vertex w at which the two rows differ, the first differing entry after swapping u and v is the edge uw. The chosen labelling must set uw red. Thus every isomorphism class has a labelling satisfying all comparisons simultaneously. The option `--no-lex` retains all labellings.

The 25-point instance also uses the 12 red-degree bound. Suppose a root has 13 red neighbours and select 13 of them to form H. Each vertex of H has degree at most 2 by the root spine. Write e for the number of edges, i for isolated vertices and t for triangles of H. Within these 13 vertices and the root, a red edge has total remaining red capacity summed over all such edges equal to e−3t. A nonedge uv has remaining blue capacity d(u)+d(v)−|N(u)∩N(v)|−2. Summing over nonedges gives 18e−117−3i+3t, using Σd²=6e−26+2i and Σ over nonedges of |N(u)∩N(v)|=2e−13+i−3t. The red capacity counted twice plus blue capacity is at most 20e−117.

For an outside vertex let B be the set of its b blue neighbours in H and h the number of edges inside B. The red pages (weight 2) and blue pages (weight 1) it contributes have total weight 2e−2Σ_{u∈B}d(u)+h+b(b−1)/2 ≥ 2e−10. On at least 23 vertices one can choose 9 outside vertices distinct from the root. Their weight exceeds the capacity by at least 27−2e ≥ 1, since e ≤ 13. This proves the bound. The option `--no-degree-cut` generates the original book constraints without this lemma. The proof is due to the theory lane, commit 879b0d1.

## Fixed-label repair

An edge flip is one change of the unordered edge's color relative to the supplied 25-vertex JSON. Radius r includes every subset of at most r flips among the 300 edges. The solver keeps the center's labelling and uses no row-order constraints.

```sh
python -m exact.repair --self-test
python -m exact.repair exact/seeds/min-spines.json --out repairs --radii 4 8 12 16 --seconds 90 --min-red-degree 7 --max-red-degree 10
python -m exact.repair_audit repairs/radius-4
```

The last command applies to a directory reporting a complete UNSAT exclusion. The formula uses a sequential upper bound on the number of flips. Every other clause in a certified instance forbids one actual red or blue book specified by its spine and distinct page vertices. Its literal is positive if the corresponding edge already has the book color at the center, negative otherwise. Thus every feasible graph inside the ball satisfies every input clause.

Initially the solver includes books that already occur in the center or can be formed by one change, sampling at most 256 per spine and color in that pass. An edge-disjoint packing of k existing books requires at least k flips. The counter groups their edges consecutively, so an explicit LRAT proof can establish a hit in each successive group and exclude radius k−1. Each edge still occurs exactly once in the full 300-edge counter.

When a model still has a book, its explicit book gives another valid clause. The probes may use lower and upper red-degree bounds. Before issuing any larger local exclusion, the solver discards those assumptions, reruns CaDiCaL on the book clauses and the radius bound alone, and replays the LRAT proof. The independent input checker reconstructs every clause from the center, radius and book lists. A feasible outcome is checked by counting every monochromatic triangle in the complete graph.

The first bundled center comes from heuristic run 0ad3369d-26a1-4007-8e61-ea4fa10dfdd9 and the other two from run bb8e50b4-71e8-48ea-84d4-1c63b114d4b3. The recorded seed hashes and limit settings are included with the solver output. The small control enumerates all 1,024 five-vertex graphs. Its all-red starting graph requires exactly five flips to avoid triangles in both colors. Both its radius-four exclusion and its radius-five witness are reproduced by the repair solver.
