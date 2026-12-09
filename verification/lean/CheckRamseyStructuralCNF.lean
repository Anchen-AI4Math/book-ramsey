import RamseyStructuralCNF

namespace RamseyCNF.StructuralImportCheck

open Std.Sat

def twoPagePaint (v : Nat) : Bool := v == 1 || v == 3 || v == 4 || v == 6

example : CNF.Sat twoPagePaint ⟨(structuralSpineClauses 1 2 [3,4,5] [6,7]).toArray⟩ :=
  structuralSpineClauses_sat twoPagePaint 1 2 [3,4,5] [6,7] (by decide) (by
    intro _ _ _ _ _
    decide)

def zeroPagePaint (v : Nat) : Bool := v == 1 || v == 2 || v == 6

example : CNF.Sat zeroPagePaint ⟨(structuralSpineClauses 1 2 [3,4,5] [6,7]).toArray⟩ :=
  structuralSpineClauses_sat zeroPagePaint 1 2 [3,4,5] [6,7] (by decide) (by
    intro _ _ _ _ seen
    have h : ([3,4,5] : List Nat).any zeroPagePaint = false := by decide
    simp_all)

#print axioms RamseyCNF.clauseSat_iff_exists
#print axioms RamseyCNF.cnfList_sat_iff
#print axioms RamseyCNF.guardedCounter_sat
#print axioms RamseyCNF.trueCount_omit
#print axioms RamseyCNF.guardedAtLeastTwo_sat
#print axioms RamseyCNF.zeroSpineClauses_sat
#print axioms RamseyCNF.structuralSpineClauses_sat
#print axioms RamseyCNF.trueCount_negated_add
#print axioms RamseyCNF.highDegreeClauses_sat
#print axioms RamseyCNF.exactlyTwoZeroClauses_sat

end RamseyCNF.StructuralImportCheck