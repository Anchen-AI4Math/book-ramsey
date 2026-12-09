# Five vertices of red degree eight

In the maximum-nine branch on 25 vertices, suppose exactly five vertices
have degree eight and the other twenty have degree nine. Let $A$ be the
five-vertex set, $k_z=|N_R(z)\cap A|$, and $K$ its induced red graph.
The sum of $k_z$ over all vertices is 40. Every pair in $A$ has red
codegree at most two, so $\sum_z\binom{k_z}{2}\le20$. The local
codegree-sum bound gives $k_i\ge2$ for $i\in A$ and total unused
codegree capacity $2k_i-4$ incident to $i$. This capacity counts red
and blue spines together, and uses bounds two on low-low pairs, two on
low-high red pairs and three on low-high blue pairs.

Let $Q$ sum the deficits $2-c_{ij}$ over the ten pairs inside $A$,
with $c_{ij}$ their red codegrees in the whole graph. If $n_2,n_4$
count vertices of $K$ of degree two and four, then

$$
Q+\sum_{z\notin A}\left[\binom{k_z}{2}-k_z+1\right]=n_2-2n_4.
$$

Indeed $\sum_z\binom{k_z}{2}=20-Q$, and
$\binom{k_i}{2}-k_i$ takes the values $-1,0,2$ for $i\in A$ with
$k_i=2,3,4$ respectively. All terms on the left are nonnegative integers.
The bracket has values $1,0,0,1,3,6$ for exterior columns of sizes zero
through five. Hence there are no exterior columns of size five. When
$k_i=2$ its row has zero unused capacity, forcing $c_{ij}=2$ for every
other low vertex and equality at every incident high spine.

Enumerate $K$ up to permutation of its five vertices. Enumerate the ten
integers $2-c_{ij}$ and the multiset of triple and quadruple columns
subject to the displayed budget and the individual row budgets. For each
low pair the number of exterior columns equal to that pair is then
determined by its prescribed codegree, after subtracting common neighbors
in $K$ and triple/quadruple columns containing both endpoints. For each
low vertex its singleton count is forced by its degree eight. Pad with
empty columns to make twenty, discarding negative counts or excess
columns. Permuting identical exterior columns or using an automorphism
of $K$ does not change feasibility.

For each remaining design, test possible high neighborhoods as subsets
of the twenty exterior vertices. Use the exact degree and all low-high
codegree limits. For each low vertex, its deficit on any one high spine
cannot exceed its total remaining deficit after the low-low pairs.
Filter on pairwise symmetry and high-high codegrees as in the seven-low
enumeration. A cutoff within a design leaves it unresolved.
