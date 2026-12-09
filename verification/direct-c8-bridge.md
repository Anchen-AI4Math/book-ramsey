# Direct exclusion for a degree-ten root with two isolates and an eight-cycle

Consider a red simple graph on 25 vertices with at most two red pages per red
spine and at most nine blue pages per blue spine. Suppose the red neighbourhood
of a chosen vertex induces two isolated vertices and a cycle of length eight.
The archived direct certificate concerns this hypothesis at the chosen root.
The other 24 vertices have unrestricted degrees.

Label the root 0, its isolates 1 and 2, the cycle in cyclic order 3 through 10,
and the remaining vertices 11 through 24. The 24 root edges and 45 pairs of
neighbours give 18 red units and 51 blue units. The remaining graph edges are
free. In each orbit of these labelled graphs choose a maximum 300-bit red-edge
word, with pairs in lexicographic order and red greater than blue. The 91
transpositions of the exterior and all 32 automorphisms of the neighbourhood
preserve the units. The eight-cycle has eight choices for the first image and
two for the next; the isolates can be independently swapped. Hence the chosen
word dominates each of its 123 images simultaneously. The finite audit checks
that every omitted comparison is forced equal by the units, identical edges or
preceding ties. The identity action contributes an empty block.

For edges in lexicographic order give variables 1 through 300 their red edge
values. A positive red or blue triangle flag is the conjunction of all three
edges having that color. Each numbered spine counter takes its 23 triangle
inputs in increasing third-vertex order, excluding the endpoints. Set the
sequential threshold variable at position i and level j when at least j of
the first i inputs are true. Then the carry and increment clauses hold, and
the overflow clause follows from the appropriate page bound. For each lex
block set its auxiliary variable to equality of the corresponding prefix of
the compared words. The three clause schemas follow from the maximum-word
property. This supplies a semantic assignment to every auxiliary variable.

## Platform proof obligations

* `RamseyCNF.PlatformPages.red_page_condition` and its companion `blue_page_condition`
  supply the graph-side numeric bounds. Distinct endpoints justify the
  complement adjacency predicate. On a spine of the opposite color the
  relevant triangle count is zero. The 600 lists in the numbered-block
  archive give the concrete ordered inputs for comparison with these terms.
* From the actual rooted isomorphism to two isolates and an eight-cycle,
  exhibit a labelling of all 25 vertices with the given 69 fixed literals.
  Transport `PageCaps` through this labelling and through the finite
  root-preserving orbit. Identify each of the 123 numerical comparisons with
  the corresponding permutation of the common 300-bit edge word. Connect
  the compressed comparisons to the shared lex-preservation theorem.
* Supply the direct instance to the shared numbered-clause decoding theorem.
  Its input must account for the 4,600 signed triangle blocks, 600 threshold
  blocks, 69 fixed literals, and 123 lex blocks. The archive records for each
  block its data and its half-open clause and fresh-variable ranges, in
  one-based DIMACS numbering. The checks in Python establish byte equality
  and coverage; a concrete Lean theorem must identify that very list with
  the formula passed to the checker.
* Use `Std.Tactic.BVDecide.LRAT.check_sound` with a kernel proof that the
  checker accepts the concrete action sequence on the concrete formula.
  Agreement of the two runtime checkers, canonical DIMACS round trip and
  input digests are diagnostic evidence. The acceptance equation for this
  instance remains to be proved in the kernel. The final composition applies
  the resulting UNSAT theorem to the graph-derived assignment.

This direct implication replaces the six degree-count intervals for this one
profile. Other root profiles, other maximum degrees, and the 24-vertex lower
witness belong to the global classification and its separate certificates.
