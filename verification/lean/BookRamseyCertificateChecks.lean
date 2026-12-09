module

public import BookRamseyPageCertificate

public section

open Std.Sat
open Std.Tactic.BVDecide
open LeapsInBounds.BookRamsey.Certificate

namespace LeapsInBounds.BookRamsey.CertificateChecks

@[expose] def opposite : CNF Nat := (CNF.empty.add [(0, true)]).add [(0, false)]
@[expose] def compatible : CNF Nat := (CNF.empty.add [(0, true)]).add [(1, false)]
@[expose] def square : CNF Nat :=
  (((CNF.empty.add [(0, true), (1, true)]).add [(0, true), (1, false)]).add
    [(0, false), (1, true)]).add [(0, false), (1, false)]

theorem opposite_unsat : opposite.Unsat := by
  intro a
  cases h : a 0 <;> simp [opposite, CNF.Clause.eval, h]

theorem square_unsat : square.Unsat := by
  intro a
  cases h : a 0 <;> cases k : a 1 <;> simp [square, CNF.Clause.eval, h, k]

/-- A closed semantic refutation can be consumed directly. -/
theorem opposite_has_no_assignment : ¬ ∃ a, opposite.Sat a :=
  excludes_of_unsat id opposite_unsat

/-- The standard checker rejects every proposed proof for these compatible units. -/
theorem compatible_rejected (p : Array LRAT.IntAction) : LRAT.check p compatible = false := by
  cases hc : LRAT.check p compatible with
  | false => rfl
  | true =>
    have model : compatible.Sat (fun n => n == 0) := by
      simp [compatible, CNF.Sat, CNF.Clause.eval]
    exact False.elim (excludes_of_lrat (P := compatible.Sat (fun n => n == 0))
      (fun h => ⟨_, h⟩) hc model)

/-- A proof with no actions is rejected even for this unsatisfiable input. -/
theorem empty_trace_rejected : LRAT.check #[] square = false := by decide +kernel

theorem count_twelve : InDegreeTenInterval 2 12 ∧ ¬ InDegreeTenInterval 3 12 := by decide
theorem count_thirteen : InDegreeTenInterval 3 13 ∧ ¬ InDegreeTenInterval 2 13 := by decide

#print axioms LeapsInBounds.BookRamsey.Certificate.sat_iff_clauses
#print axioms LeapsInBounds.BookRamsey.Certificate.excludes_of_unsat
#print axioms LeapsInBounds.BookRamsey.Certificate.excludes_of_lrat
#print axioms LeapsInBounds.BookRamsey.Certificate.excludes_cover_of_unsat
#print axioms LeapsInBounds.BookRamsey.Certificate.excludes_cover
#print axioms LeapsInBounds.BookRamsey.Certificate.degreeTen_partition
#print axioms LeapsInBounds.BookRamsey.Certificate.excludes_degreeTen_of_unsat
#print axioms LeapsInBounds.BookRamsey.Certificate.excludes_degreeTen
#print axioms LeapsInBounds.BookRamsey.Certificate.excludes_triangle_counter
#print axioms opposite_unsat
#print axioms square_unsat
#print axioms opposite_has_no_assignment
#print axioms compatible_rejected
#print axioms empty_trace_rejected
#print axioms count_twelve
#print axioms count_thirteen

end LeapsInBounds.BookRamsey.CertificateChecks
