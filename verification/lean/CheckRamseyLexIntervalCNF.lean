import RamseyLexIntervalCNF

namespace RamseyCNF.LexIntervalImportCheck

open Std.Sat

def paint (v : Nat) : Bool := v == 0 || v == 1 || v == 2

example : CNF.Sat (lexAssignment paint [(0,1),(2,3),(4,0)])
    ⟨(lexClauses Sum.inr none (liftPairs [(0,1),(2,3),(4,0)])).toArray⟩ := by
  apply freshLex_sat
  simp [lexGood, paint]

example : lexGood paint [(0,1),(2,3),(4,0)] ↔
    wordRank paint [1,3,0] ≤ wordRank paint [0,2,4] :=
  lexGood_iff_rank paint _

#print axioms RamseyCNF.lexGuard_sat_iff
#print axioms RamseyCNF.lexClauses_sat
#print axioms RamseyCNF.intervalClauses_sat
#print axioms RamseyCNF.wordRank_lt
#print axioms RamseyCNF.lexGood_iff_rank
#print axioms RamseyCNF.greatestWord_exists
#print axioms RamseyCNF.freshLex_sat
#print axioms RamseyCNF.lexGood_filter_fixed

end RamseyCNF.LexIntervalImportCheck