module
public import Lean
@[expose] public section


/-! Author-side check on existing oleans. Keep the statement and solution in
separate environments. Run only with trusted inputs. No sandbox or full replay. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let c ← importModules #[{module := `Challenge}] {}
  let s ← importModules #[{module := `LeapsInBounds.Proofs.Book310.Solution}] {}
  let sol := s.checked.get
  let mut work := []
  for n in [`Review.bookUpper, `Review.bookLower] do
    let some (.thmInfo goal) := c.checked.get.find? n | throw (IO.userError s!"missing goal {n}")
    let some (.thmInfo proof) := sol.find? n | throw (IO.userError s!"missing theorem {n}")
    unless goal.levelParams == proof.levelParams && goal.type == proof.type do
      throw (IO.userError s!"statement mismatch: {n}")
    IO.println s!"matched {n} in separate environments"
    work := n :: work
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some d := sol.find? n | throw (IO.userError s!"missing declaration {n}")
    if let .axiomInfo _ := d then axioms := axioms.insert n
    for dep in d.getUsedConstantsAsSet do
      if !seen.contains dep then work := dep :: work
  for n in [`BookRamsey.upper_3_10_25, `BookRamsey.platform_lower] do
    unless seen.contains n do throw (IO.userError s!"missing dependency {n}")
  for n in axioms do
    IO.println s!"axiom {n}"
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw (IO.userError s!"unexpected axiom {n}")
  IO.println s!"checked references to {seen.toList.length} constants"
