import RamseyNumberedTape

open RamseyCNF Std.Sat

private structure Spec where
  count : Nat
  model : ModelBlock Nat
  bindings : List (Nat × SharedAtom Nat)

private def literal (x : Int) : Literal Nat := (x.natAbs, decide (0 < x))

private def pairs : List Int → Option (List (Nat × Nat))
  | [] => some []
  | x :: y :: tail => (pairs tail).map ((x.toNat, y.toNat) :: ·)
  | _ => none

private def specOf : List Int → Option Spec
  | kind :: count :: base :: fields => do
    let make model bindings : Spec := ⟨count.toNat, model, bindings⟩
    let indexed (atoms : List (SharedAtom Nat)) :=
      atoms.zipIdx base.toNat |>.map (fun (atom, id) => (id, atom))
    match kind, fields with
    | 0, [color,x,y,z,t] =>
        pure (make (.triangle (color == 1) x.toNat y.toNat z.toNat t.toNat) [])
    | 1, [x] => pure (make (.fixed (literal x)) [])
    | 2, cap :: gate :: rest =>
        let xs := rest.map literal
        let k := cap.toNat
        let markers := if xs.length ≤ k then [] else
          (List.range xs.length).flatMap (fun i =>
            (List.range' 1 (min i k)).map (SharedAtom.count xs i))
        let model := if gate == 0 then ModelBlock.upper xs k
          else ModelBlock.guardedUpper xs k (literal gate)
        pure (make model (indexed markers))
    | 3, rest => do
        let xs ← pairs rest
        let markers := (List.range (xs.length-1)).map (SharedAtom.equalPrefix xs)
        pure (make (.lex xs) (indexed markers))
    | 4, edge :: zero :: high1 :: high2 :: rest =>
        pure (make (.spine edge.toNat zero.toNat (rest.map Int.toNat)
          [high1.toNat,high2.toNat]) [])
    | 5, guard :: rest => pure (make (.atLeastTwo [literal guard] (rest.map literal)) [])
    | _, _ => none
  | _ => none

private def numbers (line : String) : IO (List Int) :=
  (line.trimAscii.toString.splitOn " ").mapM (fun t =>
    match t.toInt? with
    | some x => pure x
    | none => throw (IO.userError s!"Invalid integer token {t}"))

private def readClause (input : IO.FS.Handle) (variables : Nat) : IO (CNF.Clause Nat) := do
  let xs ← numbers (← input.getLine)
  match xs.reverse with
  | 0 :: rev =>
    unless rev.all (fun x => x != 0 && decide (x.natAbs ≤ variables)) do
      throw (IO.userError "Literal out of range")
    pure (rev.reverse.map literal)
  | _ => throw (IO.userError "DIMACS clause lacks its terminating zero")

private def compareTape (cnf tape : System.FilePath) : IO Unit := do
  let input ← IO.FS.Handle.mk cnf .read
  let data ← IO.FS.Handle.mk tape .read
  let header := (← input.getLine).trimAscii.toString.splitOn " "
  let ["p", "cnf", variableText, clauseText] := header
    | throw (IO.userError "Expected DIMACS header")
  let (some variables, some clauses) := (variableText.toNat?, clauseText.toNat?)
    | throw (IO.userError "Invalid DIMACS header dimensions")
  let [blockCount, expectedAux] ← numbers (← data.getLine)
    | throw (IO.userError "Expected block and auxiliary counts")
  let mut descriptors := #[]
  let mut registry := Array.replicate (variables+1) (none : Option (SharedAtom Nat))
  let mut auxiliary := 0
  for _ in [:blockCount.toNat] do
    let some block := specOf (← numbers (← data.getLine))
      | throw (IO.userError "Invalid block descriptor")
    for (id, value) in block.bindings do
      if id == 0 || decide (variables < id) || registry[id]!.isSome then
        throw (IO.userError s!"Duplicate or out-of-range auxiliary {id}")
      registry := registry.set! id (some value)
      auxiliary := auxiliary + 1
    descriptors := descriptors.push (block.count, block.model)
  unless auxiliary == expectedAux.toNat && (← data.getLine).isEmpty do
    throw (IO.userError "Auxiliary count or end of descriptor tape mismatch")
  let decode := fun n => registry[n]!.getD (.input n)
  let mut visited := 0
  for ((count, model), index) in descriptors.toList.zipIdx do
    let mut block := []
    for _ in [:count] do
      block := (← readClause input variables) :: block
    unless matchesBlock decode (model, block.reverse) do
      throw (IO.userError s!"Semantic mismatch at block {index+1}, first clause {visited+1}")
    visited := visited + count
  unless visited == clauses && (← input.getLine).isEmpty do
    throw (IO.userError "Clause count or end of DIMACS mismatch")
  IO.println s!"NUMBERED_TAPE_OK {variables} {visited} {descriptors.size} {auxiliary}"

def main (args : List String) : IO Unit := do
  let [cnf, tape] := args | throw (IO.userError "Usage: <dimacs> <descriptor-tape>")
  compareTape ⟨cnf⟩ ⟨tape⟩
