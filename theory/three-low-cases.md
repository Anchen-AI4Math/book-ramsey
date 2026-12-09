# The 111-red-edge branch at order 25

Suppose a feasible coloring of $K_{25}$ has maximum red degree nine and
111 red edges. Its three degree-eight vertices form a set $A$. The 22
vertices in $T=V\setminus A$ all have red degree nine. Write $k_u$ for the
red degree of $u\in A$ inside $A$, and $p_u$ for the number of path
components in the red graph on the eight red neighbors of $u$. A singleton
counts as a path. The red page constraint gives maximum degree two in that
neighborhood. For any blue pair $uv$, its red codegree equals its blue
codegree plus $d_u+d_v-23$, so its red codegree is at most $d_u+d_v-14$.

The sum of red codegrees over all pairs incident to $u$ is $64-k_u$,
obtained by summing one less than the degrees of its red neighbors. Red
pairs contribute exactly $16-2p_u$ to this sum. Among its blue neighbors,
the $2-k_u$ low vertices each contribute at most two and the $14+k_u$ high
vertices each contribute at most three. Thus

$$
64-k_u\le16-2p_u+2(2-k_u)+3(14+k_u)=62+k_u-2p_u,
\qquad k_u\ge 1+p_u.
$$

Every vertex of $A$ has internal red degree at least one, so the graph on
$A$ is a path on three vertices or a triangle.

## Path on three vertices

Take the red edges of $A$ to be $01$ and $12$. The two endpoints have
$k=1$ and $p=0$. Their red neighborhoods consist of cycles, so each
of their incident red edges has two red pages. Their blue pairs
also attain the bounds used above, since the displayed sum is tight.
Every pair in $A$ therefore has red codegree two. The numbers of common
red neighbors in $T$ are respectively two, one, and two for pairs
$01,02,12$.

If $t$ is the number of vertices in $T$ attached in red to all three
low vertices, then $t\in\{0,1\}$. The three pair-only multiplicities are
$2-t,1-t,2-t$. The number of single attachments at each low vertex is
then determined by the red degrees $7,6,7$ from $A$ into $T$. This gives
two classes.

## Triangle

Each pair in $A$ already has one common red neighbor inside $A$, so it
has at most one additional common red neighbor in $T$. With zero triple
attachments, the three pair-only multiplicities are zero or one. The
triangle's permutations identify all choices with the same number of
nonzero pair-only multiplicities, giving four classes. With one triple
attachment all three pair-only multiplicities vanish, giving one further
class. The single multiplicities are determined by the six red neighbors
in $T$ of each vertex in $A$.

## Exterior degree and codegree constraints

Encode an exterior vertex's attachment by a mask $C\subseteq A$. It needs
exactly $9-|C|$ red neighbors in $T$. Given a low vertex $u$, its red
codegree with an exterior vertex consists of the attachments to red
neighbors of $u$ in $A$, plus the selected exterior red neighbors whose
attachments contain $u$. It is at most two if $u\in C$ and at most three
if $u\notin C$. For path endpoints both bounds hold with equality.

In the triangle case, if an internal red pair has only one common red
neighbor, that pair forces a degree-one vertex in each endpoint's red
neighborhood. Each endpoint then has $p=1$ by $k=2$ and the displayed
inequality, and its blue pairs attain their codegree bounds.

The [generator](three_low_designs.py) reconstructs the seven normalized
attachment multisets and counts the exterior degree-and-codegree row
options by attachment type. The [case list](three-low-cases.json) records the low
edges, multiplicities, expanded exterior masks, and equality rows.
These conditions are necessary, and the exterior-edge completion
remains open.

## SAT completion of the six assigned classes

Each formula has 231 primary variables, one for each exterior edge.
The exterior red degree equals nine minus the attachment size. Exterior
red pairs have red codegree at most two, and exterior blue pairs have
red codegree at most four. Fixed low common neighbors are subtracted
from these bounds. Gates use the primary variable for the exterior
pair, and auxiliary variables encode the conjunction of the two red
edges through each exterior common neighbor.

For a low vertex, the total of its red codegrees against all other
vertices is fixed by the known degrees of its red neighbors. Subtract
this total from the sum of pairwise caps to obtain the sum of nonnegative
deficits. The fixed low-low pairs consume their known share. A mixed
pair's deficit can be at most the remainder. This is the source of the
additional lower bounds in the encoder.

Vertices with equal attachments may be permuted. Choose a relabelling
whose exterior upper triangle is lexicographically greatest. Comparing
the two rows of any equal-attachment pair, with their common edge
omitted, enforces a necessary condition for that choice. Every feasible
completion has a relabelling satisfying these row comparisons.

For the two path classes let $t$ be the only exterior red neighbor
shared by the endpoints. Split the other exterior vertices into $X$
and $Y$, the red neighbors of the first and last endpoint respectively,
and $Z$, the remaining vertices. For a vertex $u\ne t$ let $a,m,c$ be
its attachment bits and let $q$ indicate the red edge $ut$. Saturation
of the two endpoint codegrees gives $d_X(u)+q=3-a-m$ and
$d_Y(u)+q=3-c-m$. Subtracting these from the exterior degree gives
$d_Z(u)-q=3+m$. The encoder writes the last equality as
$d_Z(u)+(1-q)=4+m$. At $t$ itself the three degrees are
$2-b,2-b,3+b$, where $b$ is the middle attachment bit of $t$.
At most $1-b$ red edges from $t$ go to other exterior neighbors of the
midpoint, whose two low red neighbors are already common to the pair.

For the two path classes, a red $K_4$ is impossible. Every external
vertex can have at most one red neighbor in a red $K_4$, since each of
its six red edges already has two red pages. Thus the four red degrees
sum to at most $12+21=33$. With three degree-eight vertices in the
whole graph and all other degrees nine, this requires all three low
vertices in the clique. Their induced path prevents this. The optional
CNF clauses exclude each four-set whose fixed edges are all red.
The manifest records whether the encoder used these clauses.

The single-attachment triangle class with multiplicities
$(4,6,6,0,6,0,0,0)$ is assigned to a separate search. The completion
driver for the other six classes is [three_low_sat.py](three_low_sat.py).
Each managed run schedules a single attachment class and stores its
index in the manifest alongside the certificate.
The second path class uses the eight subcases in [the cycle reduction](path-two-cycles.md).
Each subcase in the follow-up run gets the original single-instance budgets.
Each uses 51 fixed edge colors and retains only the row comparisons
between vertices in the same refined $Z$ group. All eight subcases must
have a verified UNSAT proof to exclude this attachment class.
From the checkout, run its controls with

    python -m theory.three_low_sat --controls

To regenerate the reported CNFs and replay their proofs, use

    python -m theory.three_low_sat --audit RUN_FOLDER

The final two cycle subcases use binary LRAT to reduce proof size.
The manifest records the proof format, and both encodings use the same
positive-hint LRAT checker. Binary proof records are read as a stream.

In both final subcases the shared vertex is the center of each $P_7$.
Reversing either path, or exchanging the paths and the low endpoints,
preserves the fixed coloring. Take the lexicographically greatest exterior
edge vector under the group generated by those moves and the allowed $Z$
swaps. This vector meets both sets of comparisons. The seven nonidentity
path comparisons need only inspect moved free coordinates, since all fixed
coordinates and stationary coordinates agree with their images.
