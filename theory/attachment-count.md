# Checking the maximum-degree neighborhood certificates at order 25

Let $v$ attain the maximum red degree $d$. Let $S$ be its $d$ red neighbors,
$T$ its $t=24-d$ blue neighbors, and $H,J$ the red graphs on $S,T$.
Every vertex of $H$ has degree at most two because the corresponding red
spine through $v$ has at most two pages. Integer partitions of $d$ into
paths and cycles (cycles have at least three vertices) cover every possibility.

For each $z\in T$, write $A_z$ and $B_z$ for its red and blue neighbors
in $S$, $k_z=|A_z|$, $b_z=|B_z|$, and $j_z=d_J(z)$.
The blue spine $vz$ and the degree ceiling give
$t-10\le j_z\le\min(t-1,d-k_z)$. Masks which already violate a spine
inside $S\cup\{v,z\}$ may be discarded. For $s\in S$, the available red
degree is $d-1-d_H(s)$. For a pair in $S$, count its common neighbors of
the pair's color inside $S\cup\{v\}$ and subtract from two (red) or nine
(blue). These give the ordinary local budgets checked in the program.

Let $P_S$ count monochromatic triangles on two vertices of $S$ and one
of $T$, and $P_T$ count those on two vertices of $T$ and one of $S$.
The number $p_z$ of triangles of the first kind containing $z$ is obtained
directly from its mask, so $P_S=\sum_z p_z$.
Write $y_s$ for the number of blue neighbors of $s\in S$ in $T$.
For fixed $s$, subtract the red edges within its blue neighbor set in $T$
from the red edges within its red neighbor set in $T$. This gives
$e(J)-\sum_{z:\,sz\ \mathrm{blue}}j_z$. Adding $\binom{y_s}{2}$ recovers
all monochromatic triangles for that $s$. Consequently

$$
2P_T=\sum_{z\in T}(d-2b_z)j_z+2\sum_{s\in S}\binom{y_s}{2}.
$$

For every integer $a$, the second sum is at least
$2a\sum_z b_z-2d\binom{a+1}{2}$ since $(y_s-a)(y_s-a-1)\ge0$.
Use this lower bound in each of the following two budgets.

* **Crossing spines.** Every triangle counted by $P_S+P_T$ has exactly two
  crossing spines. Thus $2(P_S+P_T)\le9dt-7\sum_z k_z$.
* **Spines inside $T$.** The root is a blue page on each blue edge of $T$.
  If $M$ counts monochromatic triangles wholly inside $T$, then
  $3M+P_T\le8\binom t2-6e(J)$. Counting mixed wedges gives
  $3M=3\binom t3-\frac32\sum_z j_z(t-1-j_z)$.

In either row, rearrange to put all terms on the left. For each mask,
replace the contribution depending on $j_z$ by its minimum over the
allowed integer range above. This yields a valid inequality
$\sum_{z\in T} f(A_z)\le C$. The checker's per-mask score is $t f(A_z)-C$.
The sum of these scores over the actual $t$ masks is nonpositive.
Nonnegative integer combinations preserve this property. If a combination
is strictly positive for every allowed mask, the profile is impossible.
All scores and all minima in the checker use arbitrary-precision integers.

The remaining profiles describe possible neighborhoods of a maximum-degree
vertex. Each excludes or admits only its own local structural condition.
Global existence still requires a feasible coloring of all 300 edges.
