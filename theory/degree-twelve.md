# A red degree bound for book-free colorings

**Theorem.** Suppose the edges of $K_n$ are colored red and blue, every red
edge has at most two common red neighbors, and every blue edge has at most
nine common blue neighbors. If $n\ge23$, then every vertex has red degree at
most 12.

**Proof.** Suppose $v$ has at least 13 red neighbors. Choose 13 of them as
$S$, and choose any nine other vertices outside $S\cup\{v\}$ as $T$.
Write $H$ for the red graph on $S$. Every neighbor of $u$ in $H$ contributes
a red page on $uv$, so $\Delta(H)\le2$. Write $e$ for its number of edges,
$i$ for its number of isolated vertices, $t$ for its number of triangles,
and $d_u$ for the degree of $u$ in $H$. In particular $e\le13$.

Count incidences between spines in $S$ and pages in $T$, giving each red
incidence weight two and each blue incidence weight one.

For $z\in T$, let $B$ be the set of its blue neighbors in $S$, let
$b=|B|$, and put $h=|E(H[B])|$. Its contribution comes from red edges
with both ends outside $B$ and blue edges with both ends inside $B$. There
are $e-\sum_{u\in B}d_u+h$ of the former, and $\binom b2-h$ of the latter.
The weighted contribution is therefore at least

$$
2e-2\sum_{u\in B}d_u+h+\binom b2
\ \ge\ 2e-4b+\binom b2\ \ge\ 2e-10.
$$

The last inequality follows from $(b-4)(b-5)\ge0$ for integral $b$.
Summing over the nine vertices of $T$ gives at least $18e-90$.

For the upper bound, each red edge of $H$ already has page $v$.
The $t$ triangles in $H$ account for a further $3t$ incidences, leaving
at most $e-3t$ red incidences from $T$.

For a blue pair $u,w$ in $S$, put $c_{uw}=|N_H(u)\cap N_H(w)|$.
Its blue pages within $S$ number $11-d_u-d_w+c_{uw}$. This leaves
$d_u+d_w-c_{uw}-2$ slots. Summing over the $78-e$ blue pairs gives

$$
\begin{aligned}
\sum_{uw\ {\rm blue}}(d_u+d_w-c_{uw}-2)
&=\sum_u d_u(12-d_u)-\sum_u\binom{d_u}{2}+3t-2(78-e)\\
&=27e-\tfrac32\sum_u d_u^2+3t-156\\
&=18e-117-3i+3t.
\end{aligned}
$$

The first line counts length-two paths by their middle vertex and removes
the $3t$ paths whose endpoints are adjacent. The last line uses
$d_u^2=3d_u-2$ at every nonisolated vertex, since $d_u\in\{1,2\}$ there.

The combined weighted capacity is at most
$2(e-3t)+18e-117-3i+3t=20e-117-3i-3t$.
The lower bound exceeds this by $27-2e+3i+3t\ge1$, a contradiction. ∎
