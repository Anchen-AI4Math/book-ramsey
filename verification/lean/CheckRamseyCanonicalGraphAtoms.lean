import RamseyCanonicalGraphAtoms

open RamseyCNF

#print axioms RamseyCNF.canonicalEdge_eval
#print axioms RamseyCNF.canonicalPage_eval
#print axioms RamseyCNF.canonicalPageCount
#print axioms RamseyCNF.canonicalDegreeCount
#print axioms RamseyCNF.canonicalPageUpper_condition
#print axioms RamseyCNF.canonicalDegreeLower_condition

example : canonicalPage false 4 12 7 = .triangle false 4 7 12 := rfl
example : canonicalPage true 4 12 1 = .triangle true 1 4 12 := rfl
example : canonicalPage true 4 12 18 = .triangle true 4 12 18 := rfl
example : canonicalEdge 24 2 = .edge 2 24 := rfl
