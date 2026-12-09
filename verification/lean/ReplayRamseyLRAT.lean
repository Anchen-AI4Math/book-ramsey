module

public import Std.Sat.CNF.Dimacs
public import Std.Tactic.BVDecide.LRAT.Checker
public import Std.Tactic.BVDecide.LRAT.Parser

public section

open Std.Sat
open Std.Tactic.BVDecide

namespace RamseyReplay

/-- The library's logical guarantee for a particular formula and proof. -/
theorem accepted_implies_unsat (cnf : CNF Nat) (proof : Array LRAT.IntAction)
    (h : LRAT.check proof cnf = true) : cnf.Unsat :=
  LRAT.check_sound proof cnf h

#print axioms accepted_implies_unsat

/-- Read this archive's canonical DIMACS, one terminated clause per line.
    The caller compares the standard library's serialization with the input. -/
def readCNF (path : System.FilePath) : IO (Nat × CNF Nat) :=
  IO.FS.withFile path .read fun handle => do
    let header ← handle.getLine
    let ["p", "cnf", vs, cs] := header.trimAscii.toString.splitOn " "
      | throw (IO.userError "invalid DIMACS header")
    let some vars := vs.toNat? | throw (IO.userError "invalid variable count")
    let some count := cs.toNat? | throw (IO.userError "invalid clause count")
    let mut cnf : CNF Nat := .emptyWithCapacity count
    for _ in [:count] do
      let line ← handle.getLine
      let fields := (line.trimAscii.toString.splitOn " ").toArray
      unless fields.back? == some "0" do
        throw (IO.userError "unterminated clause")
      let mut clause : CNF.Clause Nat := .empty
      for i in [:(fields.size - 1)] do
        let some lit := fields[i]!.toInt? | throw (IO.userError "invalid literal")
        if lit == 0 || lit.natAbs > vars then
          throw (IO.userError "literal outside declared bounds")
        clause := clause.add (lit.natAbs - 1) (lit > 0)
      cnf := cnf.add clause
    unless (← handle.getLine).isEmpty do
      throw (IO.userError "trailing clauses")
    return (vars, cnf)

end RamseyReplay

def main (args : List String) : IO UInt32 := do
  let [cnfPath, proofPath, roundTripPath] := args
    | throw (IO.userError "expected CNF, LRAT and output DIMACS paths")
  let (vars, cnf) ← RamseyReplay.readCNF cnfPath
  IO.FS.writeBinFile roundTripPath cnf.dimacs.toUTF8
  let raw ← IO.FS.readBinFile proofPath
  match LRAT.parseLRATProof raw with
  | .error error =>
    IO.eprintln s!"LRAT_PARSE_ERROR {error}"
    return 3
  | .ok actions =>
    let mut additions := 0
    let mut empties := 0
    for a in actions do
      match a with
      | .del _ => pure ()
      | .addEmpty _ _ =>
        additions := additions + 1
        empties := empties + 1
      | _ => additions := additions + 1
    let accepted := LRAT.check actions cnf
    IO.println s!"LRAT_RESULT {accepted} {vars} {cnf.clauses.size} {additions} {empties}"
    return if accepted then 0 else 2
