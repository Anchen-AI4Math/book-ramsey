import RamseyCNFBridge

namespace RamseyCNF.ImportCheck

open Std.Sat

def redPaint (v : Nat) : Bool := v < 4

example : CNF.Sat redPaint (triangleBlock true 0 1 2 3 ++ triangleBlock false 0 1 2 4) :=
  redBlueTriangle_sat redPaint 0 1 2 3 4 (by decide) (by decide)

example : ¬ CNF.Sat redPaint (triangleBlock true 0 1 2 4) := by
  rw [triangleBlock_sat_iff]
  decide

example : CNF.Clause.Sat redPaint (CNF.Clause.ofLiterals [negate (4, true), (0, false)]) :=
  counter_overflow_sat redPaint [(1, true)] (4, true) 1 0 (by decide) (by decide)

#print axioms RamseyCNF.triangleBlock_sat_iff
#print axioms RamseyCNF.redBlueTriangle_sat
#print axioms RamseyCNF.trueCount_append_one
#print axioms RamseyCNF.literalTrue_negate
#print axioms RamseyCNF.counter_carry_sat
#print axioms RamseyCNF.counter_first_sat
#print axioms RamseyCNF.counter_increment_sat
#print axioms RamseyCNF.counter_overflow_sat
#print axioms RamseyCNF.triangleValue_on_spine
#print axioms RamseyCNF.counter_zero_sat

end RamseyCNF.ImportCheck