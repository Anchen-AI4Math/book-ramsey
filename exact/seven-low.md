# Seven degree-eight vertices

Assume a feasible coloring of 25 vertices has maximum red degree 9 and exactly seven vertices of degree 8. The other 18 have degree 9, using the known elimination of degrees at most 7 in this case. Let A be the seven lower-degree vertices. Write k(z) for the number of red neighbors of z in A. The red codegree of a red pair is at most 2. A blue pair has red codegree at most d(u)+d(v)−14, since its blue book has at most 9 pages.

Every low-low pair therefore has red codegree at most 2. This gives Σ k(z)=56 and Σ choose(k(z),2) ≤ 42. For u in A, the sum of its red codegrees with the other 24 vertices, counted through its red neighbors, is 64−k(u). Its eight red partners contribute at most 16, its 6−k(u) low blue partners at most 2 each, and its 10+k(u) high blue partners at most 3 each. Hence k(u) ≥ 3. When k(u)=3, all these upper bounds are attained separately.

For low vertices with k≥3 one has choose(k,2)≥k+2·[k≥4]. For the others choose(k,2)≥k−1. Thus at most two low vertices have k≥4. If two did, the parity of the sum of the seven internal degrees would require those two degrees to have opposite parity. Their least possible values would be 4 and 5. The sum of choose(k,2) would then be at least 5·3+6+10+(56−24)−18=45. Increasing either high value only increases this lower bound. With no such vertex the internal degree sum would be 21. With one, its value is 4 or 6 by parity, and 6 already gives 6·3+15+(56−24)−18=47. Thus A has degrees 3,3,3,3,3,3,4. Each low-low pair has a tight degree-three endpoint, so all 21 low-low codegrees equal 2.

The 18 high vertices now have Σ k=34 and Σ choose(k,2)=18. None can have k=0. Such a vertex would have total red codegree 72 but a partner-wise upper bound of 9·2+7·3+8·4=71. Therefore Σ (k−1)(k−2)/2=2 implies precisely two threes; the other values are twelve twos and four ones.

## Complete case list

Label the unique vertex of A having four low neighbors as 6, with those four neighbors labelled 0–3. There are seven edges to choose among the first six vertices since the low subgraph has eleven edges. Retain the required degrees and low-low codegree bounds. All 4!·2! permutations preserving the labels' two cells and vertex 6 are used to detect equivalent low graphs.

Each high vertex attaches to a one-, two- or three-subset of A. Enumerate the two three-subsets as an unordered pair with repetition. For each low pair, the required total codegree 2 fixes the remaining number of high vertices attached exactly to that pair, after subtracting its common neighbors in A and the selected triples. The degree 8 of each low vertex then fixes its number of singleton attachments. Discard negative counts and incorrect totals. An automorphism of the low graph permutes the attachment masks, and all high vertices may be reordered independently. The manifest records every normalized multiset and its multiplicity under the low graph stabilizer.

## SAT certificate

For a fixed low graph and fixed 18 masks T(z), exactly 153 high-high edge variables remain. In the first formula, high vertex z has exactly 9−|T(z)| high red neighbors. For each low u its red codegree with z is the number of red low neighbors of u in T(z), plus red high neighbors w of z satisfying u in T(w). Its upper bound is 2 if u is in T(z), otherwise 3. For the six tight low vertices the bound is attained. Both positive and negative sequential bounds encode each equality.

If this linear relaxation survives, a full formula bounds each high-high red codegree by 2 on red spines and 4 on blue spines. A pair's contribution inside A is |T(z)∩T(w)|. Each remaining common neighbor forces a fresh indicator true. A sequential upper bound counts the indicators and two copies of the spine's red literal. This is equivalent to both capacities. The program checks 2,048 assignments against the exact indicator semantics, validates any full SAT model by independent triangle enumeration, and records an LRAT trace for every UNSAT case.

```sh
python -m exact.seven --self-test
python -m exact.seven --out seven-low-sat
python -m exact.seven --audit seven-low-sat
```

The audit regenerates the complete case list, compares every stored DIMACS clause and independently replays each LRAT derivation. The conclusion is specific to maximum degree 9 with exactly seven degree-eight vertices.
