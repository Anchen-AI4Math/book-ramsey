# Degree-coloured triple census at order 25

Assume a feasible coloring with maximum red degree 10. The independently checked minimum-degree certificates restrict the minimum degree to 7, 8 or 9. For the four degrees in increasing order let the histogram be $(n_7,n_8,n_9,n_{10})$. Generate all nonnegative histograms summing to 25 with $n_{10}>0$, $n_7+n_8+n_9>0$ and $n_7+n_9$ even.

For a given histogram use counts of unordered pairs with prescribed endpoint degrees, color and red codegree. A red pair has codegree at most two. A blue pair with degrees $a,b$ has red codegree at most $a+b-14$ by inclusion-exclusion and the blue page bound. Count triples by sorted vertex degrees and all three edge colors, breaking ties in degree by the given vertex labels. Count roots of each degree by their red neighborhood's internal degree histogram, whose entries lie in $\{0,1,2\}$. The row for roots of degree 10 uses the eight profiles in the degree-9-through-11 profile audit. All paths and cycles of the appropriate total size are allowed at other degrees.

For each colored degree-pair type, counting the third point of degree $c$ gives $n_c$ choices less the number of its endpoints of that degree. Summing the third point's red attachments to an endpoint of degree $a$ gives $a$ less the indicator that the pair is red. Summing third points with two red attachments gives the total pair codegree. For a red pair this codegree is also the degree of each endpoint in the other endpoint's red neighborhood. These identities equate the pair, triple and root counts. Both endpoints contribute when their degrees coincide.

Finally count roots of degree $d$ according to how many red neighbors $k_a$ of each degree $a$ they have. The total red codegree over pairs incident to this root is $\sum k_a(a-1)$. Its red pairs contribute at most the largest degree sum of any allowed neighborhood profile. Its blue pairs contribute at most $\sum(n_a-[a=d]-k_a)(d+a-14)$. Retain compositions that pass this necessary test. The red pairs give their first moments. Triples with a red two-edge path through the root give their second moments, with counts $k_a k_b$ for different degrees or $\binom{k_a}{2}$ for equal degrees.

The system has the form $Ax=b$ with nonnegative variables. Each variable has a combinatorial upper bound $U_j$ equal to the total number of eligible vertices, pairs or triples. An LP solver proposes signed integer row weights $w$. An exclusion is recorded only when exact arithmetic gives

$$w^Tb-\sum_j U_j\max(0,(w^TA)_j)>0.$$

Substitution of the count vector of a feasible graph would contradict this strict inequality. Run `python -m theory.degree_triples path/to/histograms.json` from the recorded checkout to reconstruct the rows and check every stored exclusion using Python integers. Counts left open by the relaxation do not supply colorings.
