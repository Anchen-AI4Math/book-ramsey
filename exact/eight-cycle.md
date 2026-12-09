# The unique degree-eight vertex at 112 red edges

Suppose a valid 25-vertex graph has one red degree 8 and twenty-four red degrees 9. Let the exceptional vertex be the root, its eight red neighbors be S, and the remaining sixteen vertices be T. On a blue pair of endpoints with degrees p and q, the red codegree is at most p+q−14. This follows by counting the other 23 vertices and using the blue codegree bound 9. Red pairs have red codegree at most 2.

The root's total red codegree with its 24 partners is 8·8=64. Its partner capacities sum to 8·2+16·3=64, so all are attained. Consequently S induces a 2-regular graph, each vertex of T attaches to a triple in S, and every vertex of S lies in six of the sixteen triples. The graph on T is 6-regular.

If S contains a triangle, its edges already have two red pages. Every triple meets that triangle in at most one vertex, giving at most 16 incidences where 18 are required. If S consists of two four-cycles, any pair from the same cycle has at most one common neighbor in T. Adjacent vertices already have the root as a common neighbor, and opposite vertices also have the two cycle neighbors. Each of the 16 triples uses a pair in one of the two cycles, exceeding the 12 available pairs. These exhaust the disconnected 2-regular possibilities, so S is an eight-cycle.

Label its vertices modulo 8. An S-pair at cyclic distance 1, 2, 3 or 4 can appear together in at most 1, 2, 3 or 3 triples, respectively. This subtracts the root and all common cycle neighbors from its red codegree bound.

| Triple representative | Multiplicity | Size of dihedral orbit | Pair distances |
| --- | --- | --- | --- |
| 0,1,2 | A | 8 | 1,1,2 |
| 0,1,3 | B | 16 | 1,2,3 |
| 0,1,4 | C | 16 | 1,3,4 |
| 0,2,4 | D | 8 | 2,2,4 |
| 0,2,5 | E | 8 | 2,3,3 |

The total is A+B+C+D+E=16. Distance-one capacities give 2A+B+C≤8. The D triples have three same-parity pairs each, and every other triple has one. The eight pairs at distance 2 and four at distance 4 have total capacity 8·2+4·3=28. Thus 16+2D≤28, so D≤6 and E≥2+A. In particular every completion contains an attachment equivalent to {0,2,5}.

## Exhaustive subcase E=2

Equality forces A=0, D=6 and B+C=8. The distance-two capacities give B+2D+E≤16, hence B≤2. Distance-four capacities give C+D≤12, hence C≤6. Therefore B=2, C=6. Each cycle edge is covered once by a B or C triple.

Choose the two cycle edges using type B. Each of the eight edges has two possible triples of its specified type. Then choose the unordered pair of E triples with repetition. This covers exactly C(8,2)·2⁸·C(9,2)=258,048 possibilities. Only monochromatic-parity triples remain to be filled. In each parity class P of four vertices let r(v) be the remaining demand of vertex v to reach six occurrences. The number of triples contained in P must be m=(Σr(v))/3. The multiplicity of P without v must be m−r(v). These equations uniquely recover all six D triples or prove the demands impossible. Check all 28 pair bounds, form the raw set and then check explicitly that its dihedral orbits are disjoint with that set as their union. Labels in T are freely permutable.

For any surviving attachment list, an exterior vertex z must take six of the other fifteen exterior vertices as red neighbors. If t is chosen, its attachment can share at most two vertices with the attachment of z. For each s in S the red codegree of s and z is the number of cycle neighbors of s in the attachment of z plus the number of the six selected vertices whose attachments contain s. The bound is 2 if s belongs to the attachment of z and 4 otherwise. An empty domain proves infeasibility by exhaustion of these six-subsets. For other cases the stored CNF enforces those same constraints and the corresponding codegree bound for every exterior pair. A decoded positive model is checked by a separate triangle census. A solver timeout remains unresolved.

The run writes its attachment list, completion outcomes, and any solver inputs and proofs to the eight-cycle artifacts directory. A saved result can be checked with `python -m exact.eight_cycle --audit DIRECTORY`. The statements about E do not assume any automorphism of the full graph.

## Catalogue for all multiplicities

For the eight rotations of {0,2,5}, their distance-two pairs are all distinct. Each can therefore occur zero, one or two times. Enumerate all 3⁸ multiplicity vectors, choosing one representative under the sixteen dihedral symmetries and retaining its full stabilizer. At fixed multiplicity E, a vector violating a point or pair capacity has no completions.

A triple of type A consumes two consecutive cycle edges. Since each cycle edge occurs at most once, all A triples correspond uniquely to a subset of starting positions whose two-edge intervals are disjoint, also across the cyclic boundary. For each uncovered cycle edge independently choose one of the four B or C triples that uses it, or leave it unused. This enumerates precisely the allowable A, B and C choices for each E vector. The remaining D triples are uniquely determined by the residual point degrees in each parity class. For residuals r(u), r(v) and m triples in that class, exactly r(u)+r(v)−m of the triples contain both u and v. Check this number against the remaining pair capacity. Incremental degree and pair bounds and D≤6 cut only impossible prefixes.

For a fixed canonical E vector the program counts every valid labelled extension and takes its quotient by that vector's stabilizer. Any automorphism of a full design preserves its E multiplicities. An extension fixed by h dihedral permutations contributes 16/h labelled designs to the full orbit. For **each** canonical E vector the program checks that the sum of these weights equals the directly counted number of its extensions times the orbit size of the E vector. It also checks that all anchor-vector orbit sizes sum to 6,561.

The catalogue is generated by `python -m exact.cycle_census --out DIRECTORY` using a local C99 compiler. In each binary record the first byte is the orbit size and the next sixteen bytes are the sorted eight-bit attachment masks. File names give E. Each file can hold up to four million representatives; the summary records both stored and total counts. The audit command `python -m exact.cycle_census --audit DIRECTORY` rechecks all stored records, their uniqueness within the dihedral action, and the E=2 reference class by class. Existence of an attachment design leaves the exterior red edges to be decided.
