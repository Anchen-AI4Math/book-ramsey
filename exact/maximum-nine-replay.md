# The 25-vertex branch with maximum red degree at most nine

Assume that each red edge of a colouring of the complete graph has at most
two red common neighbours and each blue edge at most nine blue common
neighbours. The following reduction, together with the finite certificates
listed below, rules out maximum red degree at most nine. It gives a
necessary minimum value of the *maximum* red degree.

## Four edge counts

Write $d_u$ for a red degree, $e$ for the number of red edges, and $M$
for the number of monochromatic triangles. Counting mixed wedges gives
$M=\binom{25}{3}-\tfrac12\sum_u d_u(24-d_u)$. Each monochromatic triangle
uses three spines, so $3M\le 2e+9(300-e)$. Substituting $2e=\sum d_u$
gives $\sum F(d_u)\le0$, where $F(d)=3d^2-65d+336$.

For a root of red degree $r$, let $S$ be its red neighbourhood and $T$
its blue neighbourhood. Each vertex of $T$ has at least $14-r$ red
neighbours in $T$ and at most $r-5$ in $S$. In particular $r\ge5$.
Each vertex of $S$ has at most two red neighbours in $S$, by the
red-spine condition at the root. Thus $\sum_{u\in S}d_u\le3r+(24-r)(r-5)$.
The integer inequality $F(d)\ge168-20d$ follows from $3(d-7)(d-8)\ge0$.
Use it on $S$, and use $F(d)\ge-6$ for $d\le9$ on $T$. For roots
of degree 5, 6 and 7 the resulting lower bounds on the global sum of $F$
are 512, 234 and 2.

Let $x$ count the remaining vertices of degree eight. The other vertices
have degree nine. Then $14x-150\le0$, and $225-x$ is even. To remove
$x=9$, let $A$ be the low set and $k_z=|N_R(z)\cap A|$. Both colours
give at most two common red neighbours for each low-low pair. For a blue
pair with degrees $d,h$, the bound is $d+h-14$, by inclusion-exclusion
among 23 other vertices. Hence $\sum_z\binom{k_z}{2}\le2\binom{x}{2}$.

At $u\in A$, the sum of red codegrees with all other vertices is
$64-k_u$, by counting two-step walks. Red partners contribute
$16-2p_u$, where $p_u$ counts path components, including isolated
vertices, in the maximum-degree-two graph on its eight red neighbours.
The remaining $x-1-k_u$ low and $17-x+k_u$ high blue partners
contribute at most two or three each. Thus $2k_u\ge x-1+2p_u$.
When $x=9$, this forces $k_u\ge4$ on $A$. Use
$\binom{k}{2}\ge2k-2$ for these nine vertices and
$\binom{k}{2}\ge2k-3$ on the other sixteen. Since $\sum_z k_z=8x=72$,
the lower bound is 78 and the upper bound is 72. The remaining low counts
are 7, 5, 3 and 1, giving 109, 110, 111 and 112 red edges respectively.

## Certificate coverage

| Red edges | Initial reduction | Check made by the combined replay |
|---|---|---|
| 109 | Seven low vertices. Three low-graph types give 70 admissible attachment multisets before symmetry. | Regenerate the 19 representatives and their CNFs. Replay the 19 LRAT files. |
| 110 | Five low vertices. Independent enumeration gives 136 labelled designs on the chosen low-graph representatives, with 37 orbits. | Rebuild all 40 CNFs from the low graphs and attachment masks. Match SHA-256 and replay 36 unsplit and four split proofs. The three empty columns of the last design span 0, 1, 2 or 3 red edges. |
| 111 | Three low vertices. Their graph is a path or triangle since $k_u\ge1+p_u$. | Regenerate the two path and five triangle attachment types. Replay nine path LRATs, ten cycle LRATs and the row certificates for triangle classes 5, 6 and 7. Check the incompatible cut for class 4. |
| 112 | The unique low vertex has red-codegree sum 64, equal to the sum of all its pair capacities. | Replay the exterior rows for all 16,113 eight-cycle attachment representatives and compare all 17 multiplicity bins with the independent census. |

For the 111-edge path, each endpoint attains equality in the two-step
bound. The three pairs of low vertices, ordered 01, 02, 12 with centre
1, share respectively 2, 1 and 2 exterior neighbours. The triple
multiplicity is 0 or 1. For the triangle, each pair shares at most one
exterior neighbour. Once the triple and pair multiplicities are fixed,
the three single multiplicities follow from the low degrees. The empty
count completes the 22 exterior vertices. The program compares the
resulting full count vectors under low-graph automorphisms.

In triangle class 4, two low vertices have disjoint sets of six exterior
neighbours. The red edge between them has one common red neighbour and a deficit of one at each endpoint. At either endpoint the total deficit is two and
the red-part deficit is even. Every incident blue spine therefore
attains red codegree three. Counting the cut between the two sets from
its two ends gives 11 and 12. In class 3 the independent orbit check
uses four triples of six cycle positions. Each cycle vertex occurs twice,
and adjacent cycle vertices have different two-element sets. Permuting
the four triples and applying the dihedral group to the six positions
gives the ten certified first cycles.

For 112 edges equality forces a 2-regular red neighbourhood on eight
vertices. Each of its vertices occurs in six of the sixteen exterior
triples. A triangle in this neighbourhood needs 18 incidences, but each
triple meets it at most once. Two four-cycles permit each pair within one
cycle in at most one triple. Consecutive vertices already share the root,
and opposite vertices share the root and both cycle neighbours. Each
exterior triple uses such a pair, yet only 12 pairs are available. The
remaining shape is the eight-cycle.

## Why the 110-edge formula admits every feasible graph in its design

There is a variable for each of the 190 pairs of exterior vertices.
Fixed low-high red adjacencies are given by the bits in each column.
Every exterior row has red sum nine minus its column weight. A low
vertex $u$ has $k_u$ red low neighbours and total codegree
$64-k_u$. Its capacities over all red and blue partners sum to
$60+k_u$. Subtract the four known low-low deficits from $2k_u-4$
to obtain its remaining budget. Each single low-high codegree lies
between its capacity minus that budget and its capacity. Subtracting
the common vertices inside the low set gives exactly the row intervals.

For each high-high pair, auxiliary variables are the conjunctions of
the two candidate red edges to each other exterior vertex. Counting
these plus the shared low neighbours gives an upper bound of four for
each pair, tightened to two when its edge is red.

For the split design, an empty-column vertex has nine high red neighbours.
Its codegree sum is 72 and its capacities sum to
$9\cdot2+5\cdot3+10\cdot4=73$. The deficit on its red neighbours is
even, being $18-2e(N_R(z))$, so all red spines there attain two. The
remaining unit lies on one blue spine. Set that spine's deficit flag to
true, sharing it across its two endpoints when both are empty. Set every
prefix-counter variable to the corresponding partial-sum comparison.
These assignments satisfy the gated counters and the split constraints.

Exterior vertices with an identical column may be swapped. Choose the
lexicographically greatest upper-triangular edge string among these
relabellings. For a transposition of $x<y$, the first differing
coordinate favours the chosen string exactly when the row of $x$
exceeds that of $y$ after omitting their two indices. Hence all
same-column comparisons are satisfied simultaneously. The three empty
vertices stay within their group, preserving the split.

## Replay

Use Python 3.11 or later with assertions enabled, a local C++17 compiler
and the archived project files. Run the following from the repository
root with a fresh output directory.

```sh
python -m exact.maximum_nine --root ARCHIVE_DIRECTORY --out NEW_OUTPUT_DIRECTORY
```

The four numbered JSON files contain the certificate fingerprints and the
per-branch counts. The combined coverage file is written only after every
check succeeds. The graph-to-CNF implication uses the arguments above and
the existing per-case reduction proofs. The LRAT and row-tree replays
verify the resulting finite instances.
