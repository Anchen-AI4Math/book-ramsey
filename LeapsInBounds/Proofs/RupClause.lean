module

public import Std.Sat.CNF.Dimacs

@[expose] public section

/-! Clause semantics shared by the counting proof and the list checker. -/
namespace LeapsInBounds.Proofs.Rup

open Std.Sat

/-- A literal: a variable together with the value it must take. -/
abbrev Lit := Nat × Bool

/-- A clause: a list of literals. -/
abbrev Clause := List Lit

/-- `b` satisfies the clause: some literal of `c` takes its value under `b`. -/
def holdsB (b : Nat → Bool) (c : Clause) : Bool := c.any (fun l => b l.1 == l.2)

theorem clause_eval_eq {a : Nat → Bool} {c : CNF.Clause Nat} :
    c.eval a = holdsB a c.literals := by
  unfold holdsB
  induction c using CNF.Clause.inductionOn with
  | empty => simp
  | add c atom pol ih => simp [ih, Bool.or_comm]

end LeapsInBounds.Proofs.Rup
