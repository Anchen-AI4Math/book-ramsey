# Completing the sixteen exterior vertices

The 112-red-edge branch has a root of red degree eight with red neighbors S inducing an eight-cycle. Each of the sixteen other vertices t attaches to three vertices of S, and needs six red neighbors among the fifteen other exterior vertices. The input catalogue and its dihedral coverage argument are in `eight-cycle.md`. Its 16,113 representatives are re-generated on the run and the concatenation of all bins is checked against the archived, fully audited SHA-256.

For fixed attachment masks Q(t), a possible exterior row is any six-subset r(t) of the other exterior vertices. For each s in the cycle the red codegree of s,t is the number of cycle neighbors of s in Q(t) plus the number of members of r(t) whose masks contain s. The cap is two for a red pair and four for a blue pair, since all these vertices have degree nine. Equal masks already give three common red neighbors, so the corresponding spine must be blue.

For distinct exterior vertices t,u two rows are compatible when they give the same color to tu and their common red pages number at most two on red and four on blue, using |Q(t)∩Q(u)|+|r(t)∩r(u)|. A system of pairwise compatible rows gives the full red graph. The root-pair and cycle-pair conditions were already checked by the incidence catalogue. An actual feasible coloring supplies one of the row choices at each branching vertex.

## Compact certificate

The deterministic search chooses an unassigned vertex of smallest remaining domain and branches on every compatible row in increasing order of its ordinary sixteen-bit mask. Each proof byte identifies that branching vertex. The number of children follows from the previous choices and the attachment list. A vertex with an empty domain gives a leaf. A one-byte proof, for example, identifies an empty root row. An inconsistent branch may be eliminated only by testing its rows against earlier assigned rows. A node cutoff retains that design as unresolved.

The separate Python reader reconstructs each domain directly from the attachment and assigned rows. For a blue mixed pair it counts the common blue cycle vertices and uses 15−6−6+|r(t)∩N(s)| common blue exterior points. For a blue exterior pair it counts one blue root, the common blue cycle vertices and 14−6−6+|r(t)∩r(u)| common blue exterior points. All eligible rows require a subtree, including singletons. The reader rejects a duplicated split vertex, an assignment of all sixteen vertices without a contradiction, and any missing or extra certificate byte.

Each line of `cases.tsv` gives the 025 multiplicity E, zero-based catalogue index, labelled orbit weight, result (0 excluded, 1 witness, −1 cutoff), visited nodes and byte offset in `trees.bin`. Only excluded rows contribute bytes. The inputs and traces are saved per batch and a full witness is independently recounted by both triangle and spine enumeration.

## LRAT conversion

Run `python -m exact.cycle_tree DIRECTORY E INDEX --lrat NEW-DIRECTORY` to export and replay a particular refutation. Each exterior vertex v gets a positive cover clause over selectors for its allowed rows. A pair of incompatible selectors supplies a binary negative clause. The exporter materializes only the binary clauses actually needed by that proof. Each input clause is necessary for a genuine completion.

At a tree node with assigned selectors P the derived clause is the disjunction of their negations. Assume P for reverse unit propagation. Every possible row of the split vertex is then negated either by an input clause for incompatibility with an ancestor or by the corresponding child proof. The cover clause gives the final conflict. The root derives the empty clause. This yields one positive-hint LRAT addition per tree byte. The checker replays the stored CNF and LRAT on export; the run also saves a converted example. To check the entire compact archive, use `python -m exact.cycle_outer --audit DIRECTORY`.
