module

public import Std.Sat.CNF.Dimacs
public import Std.Tactic.BVDecide.LRAT.Checker
public import Std.Tactic.BVDecide.LRAT.Parser

@[expose] public section

/-!
# LRAT replay: the kernel-side interface for offline certificates

This module brings the experimental-branch wrapper
`RamseyReplay.accepted_implies_unsat` into the baseline.  It is the common
interface used later to connect the offline LRAT certificates of Sections 4–6
back to the Lean kernel: a certificate is replayed by the standard library's
verified checker `Std.Tactic.BVDecide.LRAT.check`, and this theorem turns
acceptance into `cnf.Unsat` without any extra axiom.

Nothing here depends on Mathlib, so importing this module into a certificate
module does not drag the whole platform chain along.  The executable replay
tool (DIMACS reader plus `main`) lives in
`verification/lean/ReplayRamseyLRAT.lean`.

The wrapper is deliberately thin: the logical content is
`Std.Tactic.BVDecide.LRAT.check_sound`, whose proof is
`Std.Tactic.BVDecide.LRAT.Internal.compactLratChecker_sound`.  Keeping it as a
named theorem in this project means that `#print axioms` on the certificates of
this repository reports the axioms actually used, rather than requiring every
consumer to unfold the standard library's namespace.
-/

namespace LeapsInBounds.Proofs.RamseyReplay

open Std.Sat
open Std.Tactic.BVDecide

/-- The standard library's logical guarantee for a particular formula and
proof: if the verified LRAT checker accepts `proof` as a certificate for `cnf`,
then `cnf` is unsatisfiable. -/
theorem accepted_implies_unsat (cnf : CNF Nat) (proof : Array LRAT.IntAction)
    (h : LRAT.check proof cnf = true) : cnf.Unsat :=
  LRAT.check_sound proof cnf h

/-- The same statement spelled with the standard library's own hypothesis
shape `check proof cnf`, for callers that obtain the acceptance fact from the
checker's boolean directly. -/
theorem accepted_implies_unsat' (cnf : CNF Nat) (proof : Array LRAT.IntAction)
    (h : LRAT.check proof cnf) : cnf.Unsat :=
  LRAT.check_sound proof cnf h

end LeapsInBounds.Proofs.RamseyReplay
