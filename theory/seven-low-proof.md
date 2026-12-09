# The seven degree-eight vertices at maximum degree nine

Let $A$ be the seven vertices of red degree eight in a feasible coloring of
$K_{25}$, with every other red degree nine. Put $k_z=|A\cap N_R(z)|$ and
let $p_u$ count the path components, including isolates, in $N_R(u)$.
The local degree calculation in the maximum-nine lemma gives $k_u\ge3+p_u$
for $u\in A$. All pairs in $A$ have red codegree at most two, so
$\sum_z\binom{k_z}{2}\le42$, while $\sum_z k_z=56$.

For vertices in $A$, $\binom{k}{2}-k$ takes values $0,2,5$ at $k=3,4,5$
and increases thereafter. Outside $A$ use $\binom{k}{2}\ge k-1$.
This leaves an excess of at most $42-(56-18)=4$. Thus all degrees inside
$A$ are three or four, at most two of them four. The handshake lemma inside
$A$ forces exactly one vertex of internal degree four. All six others have
$p=0$ and zero unused book pages at every incident spine, as follows from
the local slack $1-7+2k=0$. For a blue spine $uv$, zero slack gives red
codegree $d_u+d_v-14$; for a red spine it gives red codegree two.
In particular every pair in $A$ has red codegree exactly two.

The exterior $18$ vertices have $\sum k_z=34$ and
$\sum\binom{k_z}{2}=42-6\binom32-\binom42=18$. For a degree-nine
vertex, summing its red codegrees gives $72-k_z$. The corresponding upper
bound is $18+3(7-k_z)+4(8+k_z)=71+k_z$ by counting its red neighbors,
degree-eight blue neighbors and degree-nine blue neighbors. Thus $k_z\ge1$.
Since $\binom{k}{2}-(k-1)=(k-1)(k-2)/2$, the exterior contains exactly
two vertices with $k=3$, twelve with $k=2$, and four with $k=1$.

The enumeration fixes the exceptional degree-four vertex as $0$ and its
neighbors as $1,2,3,4$. There are seven edges left to place among $1,\ldots,6$.
Permuting those four neighbors and the two nonneighbors preserves this
normalization. For each low graph and each unordered choice of the two
three-element exterior columns (repetition allowed), every two-element
column multiplicity is forced by the common-neighbor count of its pair.
The remaining singleton multiplicities are forced by degree eight. Reject
negative multiplicities and fix the order of the exterior columns by
sorting. Every feasible graph with this degree sequence has such a labeling.

For an exterior vertex $z$ having column $C_z$, a possible exterior
neighborhood is a subset of the other $17$ vertices of size $9-|C_z|$.
For each of the six saturated low vertices, its red codegree with $z$
equals two on a red pair and three on a blue pair. For the exceptional
low vertex the same bounds apply as inequalities. The checker enforces
these seven conditions when forming each vertex's domain. For each pair
of exterior vertices, choices must agree on the common edge and their total
red codegree must be at most two on a red pair or four on a blue pair.
These constraints enforce all remaining spines. Exhaustive branching on the
domains, with a contradiction whenever one becomes empty, tests completion.
