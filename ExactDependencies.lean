module
public import Lean
@[expose] public section


/-! Standalone diagnostic for the compiled theorem. This file is never imported
by a proof. Follow constant references in types and bodies, including the
proofs of imported theorems, independently of module-level import lists. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `RamseyExact}] {}
  let kernelEnv := env.checked.get
  let mut todo := [`BookRamsey.ramsey_3_10]
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := kernelEnv.find? n | throw (IO.userError s!"missing {n}")
    if let .axiomInfo _ := ci then axs := axs.insert n
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then todo := d :: todo
  IO.println s!"reachable constants {seen.toList.length}"
  for ax in axs do IO.println s!"axiom {ax}"
  let standard := [`propext, `Classical.choice, `Quot.sound]
  unless axs.toList.length == standard.length && standard.all axs.contains do
    throw (IO.userError "unexpected axiom set")
  let required := [
    `BookRamsey.ramsey_3_10,
    `BookRamsey.SevenDesigns.exact_iff,
    `BookRamsey.SevenDesigns.closed,
    `BookRamsey.TwoDesigns.closed,
    `BookRamsey.platform_lower,
    `LeapsInBounds.Proofs.SevenLowFinish.exclude_109,
    `LeapsInBounds.Proofs.SevenLow.Cells.cellCNF_unsat,
    `LeapsInBounds.Proofs.SevenLow.Cells.refute,
    `LratBits.unsat_of_checkBits,
    `LeapsInBounds.Proofs.SevenLow.Case000Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case001Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case002Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case003Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case004Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case005Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case006Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case007Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case008Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case009Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case010Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case011Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case012Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case013Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case014Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case015Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case016Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case017Bits.accepted,
    `LeapsInBounds.Proofs.SevenLow.Case018Bits.accepted,
    `LeapsInBounds.Proofs.SevenLowFinish.maxNineFamilies_of_remaining,
    `LeapsInBounds.Proofs.BookRamseyDegreeTenFinish.upper_bound_3_10_25_of_max_nine,
    `LeapsInBounds.Proofs.OneLow112.Packed.exclude_112,
    `LeapsInBounds.Proofs.WeightedEdgeCover.checkCert_sound,
    `LeapsInBounds.Proofs.IncidenceCuts.propagate,
    `LeapsInBounds.Proofs.BookRamseyDefectCommutator.commutator_column_bounds,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.counts_deficit_interval,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.RealizedQuot.tight_cut,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.RealizedQuot.overlap_cut,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.RealizedQuot.red_cost,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Trio.exclude,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G00.exclude,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G20.exclude,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21.exclude,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23.exclude,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Duel.eliminate,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.eliminate,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.exclude,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project.Dual.exclude,
    `LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.exclude]
  for n in required do
    unless seen.contains n do throw (IO.userError s!"not reachable: {n}")
    IO.println s!"used {n}"
