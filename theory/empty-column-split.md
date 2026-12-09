# Splitting the remaining five-low design

Assume that five vertices have red degree eight and all others have red
degree nine. In the remaining incidence design three degree-nine vertices
have no red neighbor of degree eight. Call these vertices $Z$.

Fix $z\in Z$. Summing red codegrees with $z$ over every other vertex gives
$9(9-1)=72$, because every red neighbor of $z$ has degree nine. The nine
red spines have red codegree at most two. Each of the five degree-eight blue
neighbors has red codegree at most three, and each of the other ten blue
neighbors has red codegree at most four. Thus the total capacity is
$9\cdot2+5\cdot3+10\cdot4=73$. The unused capacity is one.

Red spines through $z$ have total red codegree equal to twice the number
of edges among its nine red neighbors. Their unused capacity is therefore
even, so it is zero. All nine red spines attain codegree two. Exactly one
incident blue spine falls one below capacity, and every other blue spine
attains capacity. The solver encodes these conditions with at most one
exception flag per $z$; a blue pair with both ends in $Z$ shares one flag
between its two endpoints.

The four formulas specify zero, one, two or three red edges within $Z$.
They cover all labelings and are disjoint. This count is invariant under
the label permutations used to sort vertices with identical incidence
columns. No ordering exchanges vertices with unequal columns.
