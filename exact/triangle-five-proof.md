# Two double attachments in the 111-red-edge branch

Assume a 25-vertex coloring avoids a red three-page and a blue ten-page book. In this branch three vertices have red degree eight, all others nine, and the three lower-degree vertices form a red triangle $a,b,c$. Put $S_i=N_R(i)\setminus\{a,b,c\}$ and let $C(x)$ be the low neighbors of a high vertex. The two double attachments in case 5 are $C(p)=\{a,b\}$ and $C(q)=\{a,c\}$. Write $X,B,C,E$ for the sets attached to just $a,b,c$ and to none, respectively. Their sizes are 4,5,5,6.

## Counting the missing common neighbors

For a blue spine $uv$, its blue pages number $23-d_u-d_v+|N_R(u)\cap N_R(v)|$. Thus the upper bounds on common red neighbors are 2 on red pairs and $d_u+d_v-14$ on blue pairs. For a low $i$ and high $x$ write $e_i(x)$ for the shortfall from this bound. Removing the common low neighbors gives

    deg(x, S_i) = 3 - |C(x)| - e_i(x).

A low vertex has total common-neighbor capacity $8(2)+16(3)=64$, and its actual sum is $2(7)+6(8)=62$. If $m_i$ is the number of double attachments in $S_i$, its two low partners use $2-m_i$ of the shortfall. Consequently the sum of $e_i(x)$ on high vertices is $m_i$. The shortfall on red neighbors is even since it is $16-2e(N_R(i))$. For $b,c$ the low-low spine $bc$ already has positive shortfall. Hence all of the shortfall at either vertex occurs on red neighbors.

Double counting incidences from $S_j$ to $S_i$ gives

    sum over S_j of e_i - sum over S_i of e_j = m_i - m_j.

This holds even when the sets overlap by counting ordered adjacent pairs. Here $(m_a,m_b,m_c)=(2,1,1)$ and $S_b,S_c$ are disjoint. Applying the identity with $i=a$ and $j=b,c$ shows the sums of $e_a$ over $S_b,S_c$ equal one each, and $e_b,e_c$ vanish on $S_a$. In particular $e_b(p)=e_c(q)=0$.

## Root neighborhoods and the 40 cases

The red neighborhood of any vertex has maximum degree two. There is no red four-clique here. Each of its 21 outside vertices would have at most one red neighbor in the clique, so its four degrees would sum to at most 33. This would require all three low vertices and a common high neighbor; there is no triple attachment.

In $N_R(b)$, the path $c-a-p$ must extend from $p$ to one vertex in $B$, denoted $B_0$. The other endpoint of this component lies in $B$, since exactly one high red neighbor has shortfall one. All remaining components are cycles of length at least four. Thus $B$ is a path on five vertices starting at $B_0$, or $B_0$ is isolated in $B$ and the remaining four induce a cycle. The lone high shortfall at $b$ is respectively at the far end of the path or at $B_0$. The analogous description at $c$ starts at $q,C_0$.

In $N_R(a)$ the path $p-b-c-q$ is fixed. Each of the four $X$ vertices has red degree two in this neighborhood. Each of $p,q$ may have shortfall at most one there and their sum is even. Both shortfalls equal one, or both vanish. In the former case the four $X$ form a cycle. In the latter the components form either two four-cycles with $pq$ red or one eight-cycle. In each two-component alternative $p,q$ have no red neighbor in $X$. The blue spine $pc$ is tight, so $p$ has one neighbor in $C\cup\{q\}$, and $p$ has one neighbor in $B$. Similarly $q$ has one in $B\cup\{p\}$ and one in $C$. Each must have five red neighbors in the six-point $E$, giving at least four common neighbors there plus $a$. This exceeds the high-pair maximum of four.

Fix the resulting eight-cycle by taking the exterior path $p-X_0-X_1-X_2-X_3-q$. Both shortfalls at $p,q$ vanish. The shortfall at $a$ now falls on one vertex of $B$ and one of $C$. The other neighbors of $p$, apart from lows, are $B_0,C_j$ and four vertices of $E$. For $q$ they are $C_0,B_i$ and four vertices of $E$. Two four-subsets of a six-set are classified by their intersection size $t\ge 2$. The common neighbors of the blue pair $pq$ number $1+t+[i=0]+[j=0]\le4$.

On either five-set the marked position has five choices on the rooted path, two on the cycle with isolated root. Interchanging $b,c$ also interchanges $p,q$ and reverses the fixed $X$-path. Use an unordered pair of the seven marked shapes. There are 25 pairs when $t=2$, and 15 when $t=3$. For each pair the code takes one shortfall position per orbit under the rooted, marked five-set automorphisms, with product orbit weights. It retains both shortfall orders when the two marked shapes coincide. Their weights sum to 25 per fixed skeleton.

## Completion and certificates

For each of the 20 vertices in $X,B,C,E$, the first displayed equation determines its red degrees into all four sets. Subtract $xp,xq$ as appropriate to remove the double-attachment vertices from each $S_i$. The degree into $E$ is the remaining degree after removing the known core and three other groups. On every free-free pair the maximum red codegree is two for a red edge and four for a blue edge.

Write $d_G(z)=|N_R(z)\cap G|$. Inside $G$, the sum of all pair codegrees is $\sum_z {d_G(z)\choose2}$. Across disjoint groups $G,H$ it is $\sum_z d_G(z)d_H(z)$. For a proposed row at $x$, the sum to the other vertices in $G$ is $\sum_{z\in N_R(x)}d_G(z)-[x\in G]d_x$. Each sum is bounded by the sum of the corresponding spine capacities. A failed degree, cut, or codegree inequality is saved together with its indices. Otherwise the row search branches on every possible red neighborhood of its recorded pivot, preserving degrees, fixed edges, symmetry of adjacency and page bounds. The separate tree replay counts blue pages directly on complete rows. An expired limit leaves the placement open. Any complete graph is checked by both the graph verifier and the independent triangle counter.

Replay a run from its committed branch with `python -B -m exact.triangle_five --audit DIRECTORY`.
