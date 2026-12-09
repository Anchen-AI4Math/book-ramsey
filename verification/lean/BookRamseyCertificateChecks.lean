module

public import BookRamseyCertificate
import all Std.Tactic.BVDecide.LRAT.Checker
import all Std.Tactic.BVDecide.LRAT.Internal.CompactLRATChecker
import all Std.Tactic.BVDecide.LRAT.Internal.Convert

public section

open Std.Sat
open Std.Tactic.BVDecide
open LeapsInBounds.BookRamsey.Certificate

namespace LeapsInBounds.BookRamsey.CertificateChecks

@[expose] def unit (x : Nat) (positive : Bool) : CNF.Clause Nat :=
  [(x, positive)]

@[expose] def opposite : CNF Nat := (CNF.empty.add (unit 0 true)).add (unit 0 false)
@[expose] def compatible : CNF Nat := (CNF.empty.add (unit 0 true)).add (unit 1 false)
@[expose] def emptyProof : Array LRAT.IntAction := #[.addEmpty 3 #[1, 2]]

/-- All four binary clauses, with no initial unit to propagate. -/
@[expose] def square : CNF Nat := ⟨#[
  [(0, true), (1, true)], [(0, true), (1, false)],
  [(0, false), (1, true)], [(0, false), (1, false)]]⟩

set_option maxRecDepth 4096 in
theorem opposite_checked : LRAT.check emptyProof opposite = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem compatible_rejected : LRAT.check emptyProof compatible = false := by decide +kernel

set_option maxRecDepth 4096 in
theorem nonunit_hint_rejected :
    LRAT.check #[.addEmpty 5 #[1]] square = false := by decide +kernel

/-- This imported application is closed, including the check equality. -/
theorem opposite_has_no_assignment : ¬ ∃ a, opposite.Sat a :=
  excludes_of_lrat id opposite_checked

-- Exercise both directions of the partition at a boundary between archived proofs.
theorem count_twelve : InDegreeTenInterval 2 12 ∧ ¬ InDegreeTenInterval 3 12 := by decide
theorem count_thirteen : InDegreeTenInterval 3 13 ∧ ¬ InDegreeTenInterval 2 13 := by decide

#print axioms LeapsInBounds.BookRamsey.Certificate.sat_iff_clauses
#print axioms LeapsInBounds.BookRamsey.Certificate.excludes_of_lrat
#print axioms LeapsInBounds.BookRamsey.Certificate.excludes_cover
#print axioms LeapsInBounds.BookRamsey.Certificate.degreeTen_partition
#print axioms LeapsInBounds.BookRamsey.Certificate.excludes_degreeTen
#print axioms opposite_checked
#print axioms compatible_rejected
#print axioms nonunit_hint_rejected
#print axioms opposite_has_no_assignment
#print axioms count_twelve
#print axioms count_thirteen

end LeapsInBounds.BookRamsey.CertificateChecks
