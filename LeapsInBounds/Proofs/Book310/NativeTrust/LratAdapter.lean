module

public import LeapsInBounds.Proofs.Book310.NativeTrust.LratBits
public import LeapsInBounds.Proofs.Book310.NativeTrust.LratBitsSound
public import Std.Sat.CNF
public import LeapsInBounds.Proofs.RupClause

@[expose] public section

/-! Modified for Lean 4.36. Read the literal sequence of each packed clause. -/
namespace LratBits
open Std.Sat

/-- The clauses of a CNF as literal lists. -/
def toL (cnf : CNF Nat) : List (List (Nat × Bool)) := cnf.clauses.toList.map CNF.Clause.literals

/-- Soundness against core's notion: acceptance implies `CNF.Unsat`. -/
theorem unsat_of_checkBits (cnf : CNF Nat) (acts : List (List BAct))
    (h : checkBits (toL cnf) acts = true) : cnf.Unsat := by
  intro a
  have h1 := unsat_list_of_checkBits _ acts h a
  show cnf.clauses.all (fun c => CNF.Clause.eval a c) = false
  rw [← Array.all_toList]
  unfold toL at h1
  rw [List.all_map] at h1
  simp only [LeapsInBounds.Proofs.Rup.clause_eval_eq]
  exact h1

end LratBits
