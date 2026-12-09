# Degree bounds for a red $B_3$ and blue $B_{10}$

Write $B_k$ for $k$ triangles sharing an edge. Call a red-blue coloring
of the complete graph feasible if every red edge has at most two common red
neighbors and every blue edge has at most nine common blue neighbors.

## A red degree cut

**Lemma.** Every vertex in a feasible coloring on $n\ge25$ vertices has red
degree at most 13.

**Proof.** Suppose $v$ has at least 14 red neighbors. Choose 14 of them as
$S$, and write $H$ for the red graph induced by $S$. The red edge from
$v$ to each $x\in S$ has at most two red pages, so $d_H(x)\le2$.
For a blue pair $x,y\in S$, at least $12-d_H(x)-d_H(y)$ vertices of
$S$ are blue neighbors of both. Hence $d_H(x)+d_H(y)\ge3$.
An isolated vertex would violate this inequality with any other vertex.
Degree-one vertices must all be pairwise adjacent, so there are at most
two. Thus $e=|E(H)|\ge13$.

Set $T=V\setminus(S\cup\{v\})$ and $t=|T|=n-15\ge10$. For
$z\in T$, let $b_z$ be the number of its blue neighbors in $S$.
Those vertices meet at most $2b_z$ edges of $H$. Hence $z$ is a red
page for at least $e-2b_z$ edges of $H$. Each such edge already has
the red page $v$, so it has room for at most one page from $T$.
Summing gives $2\sum_z b_z\ge(t-1)e$.

Each blue pair in $S$ has at least $12-2-2=8$ blue pages inside $S$,
leaving at most one blue page in $T$. The total number of incidences
between such blue pairs and their blue pages in $T$ is therefore at most
$91-e\le78$. Among the $b_z$ blue neighbors of $z$ in $S$ there
are at most $b_z$ red edges by the degree bound. Thus $z$ contributes
at least $\binom{b_z}{2}-b_z\ge4b_z-15$ incidences. The last inequality
follows from $(b_z-5)(b_z-6)\ge0$ for integer $b_z$.
Summing gives at least
$2(t-1)e-15t\ge11t-26\ge84$ incidences, a contradiction. ∎

## An elementary upper bound for comparison

**Proposition.** Every coloring of $K_{28}$ contains a red $B_3$ or
a blue $B_{10}$.

**Proof.** Write $d_v$ for red degrees and $M$ for the number of
monochromatic triangles. Counting mixed-color wedges gives
$M=\binom n3-\frac12\sum_v d_v(n-1-d_v)$, since each nonmonochromatic
triangle contains exactly two such wedges. Under feasibility, summing pages
over edges gives $3M\le9\binom n2-\frac72\sum_v d_v$. Combining yields

$$
\sum_v \left(3d_v^2-(3n-10)d_v+(n-1)(n-11)\right)\le0.
$$

At $n=28$ each summand is $((3d_v-37)^2+8)/3>0$, a contradiction. ∎

These are necessary conditions for arbitrary colorings. A search may impose
the degree cut regardless of its symmetry assumptions. An independent
literature comparison is needed to assess whether either conclusion improves
a published bound.
