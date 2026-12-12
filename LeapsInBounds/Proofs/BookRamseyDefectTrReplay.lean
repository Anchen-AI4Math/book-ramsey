module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
public import LeapsInBounds.Proofs.BookRamseyDefectTrDigits
public meta import Lean

public section
namespace LeapsInBounds.Proofs.TriangleAdvice
open Lean Elab Command

/-! Reconstruct the masks and unit steps as ordinary Lean declarations.
Only numbers from the stream enter the syntax. Each conclusion is checked
by a cut lemma or IncidenceCuts.propagate with a kernel decision. -/

private meta structure Row where
  pos : Nat
  neg : Nat
  args : String
  term : String

private meta def readMask : Reader Nat := do
  let mut bit := 0
  let mut m := 0
  for _ in [:(← nextNat)] do
    bit := bit + (← nextNat)
    m := m ||| (1 <<< bit)
  return m

private meta def mask (xs : List Nat) := xs.foldl (fun n x => n ||| (1 <<< x)) 0
private meta def words (xs : List Nat) := String.intercalate " " (xs.map toString)
private meta def finset (xs : List Nat) :=
  if xs.isEmpty then "∅" else "{" ++ String.intercalate "," (xs.map toString) ++ "}"

/-- Try cuts newest first. Keep only forced bits used by the contradiction.
This reconstructs hints, while the existing check verifies every step. -/
private meta def recover (a b : Nat) (prev : Array Row) : Reader (List Nat) := do
  let mut x := a
  let mut y := b
  let mut forced : List (Nat × Nat) := []
  for _ in [:prev.size+1] do
    let before := x ||| y
    for j in [:prev.size] do
      let i := prev.size - j - 1
      let some r := prev[i]? | throw "missing row"
      if (r.pos &&& y) != 0 || (r.neg &&& x) != 0 then continue
      let p := r.pos - (r.pos &&& x)
      let q := r.neg - (r.neg &&& y)
      let bit := p ||| q
      if bit == 0 then
        let mut need := (r.pos - (r.pos &&& a)) ||| (r.neg - (r.neg &&& b))
        let mut ids := [i]
        for (idx,flag) in forced do
          if need &&& flag == 0 then continue
          let some z := prev[idx]? | throw "missing premise"
          ids := idx :: ids
          need := (need ||| (z.pos - (z.pos &&& a)) ||| (z.neg - (z.neg &&& b))) ^^^ flag
        unless need == 0 do throw "incomplete propagation chain"
        return ids
      if bit &&& (bit-1) != 0 then continue
      x := x ||| q
      y := y ||| p
      forced := (i,bit) :: forced
    if x ||| y == before then break
  throw "no contradiction found"

private meta def row (prev : Array Row) : Reader Row := do
  let op ← nextNat
  if op < 3 then
    let args ← many (#[2,3,1][op]!)
    let name := #["fullCut","twoCut","bareCut"][op]!
    return ⟨0, ← readMask, "s h", name ++ " s h " ++ words args⟩
  if op < 5 then
    let ids ← many (op-2)
    let name := if op == 3 then "oneCut" else "pairCut"
    return ⟨mask ids, 0, "s h eq", name ++ " s h eq " ++ words (ids ++ [← nextNat])⟩
  if op < 7 then
    let ids ← many (← nextNat)
    if op == 6 then
      return ⟨mask ids, 0, "s h ht", "tintCut s h ht " ++ finset ids ++ " " ++ words (← many 2)⟩
    let u ← many (← nextNat)
    let v ← many (← nextNat)
    return ⟨mask ids, 0, "s h eq", "manyCut s h eq " ++ finset ids ++ " " ++
      finset u ++ " " ++ finset v ++ " " ++ toString (← nextNat)⟩
  unless op == 7 do throw "unknown cut"
  let a ← readMask
  let b ← readMask
  let mut x := a
  let mut y := b
  let mut tinted := false
  let mut useEq := false
  let mut steps := []
  for i in ← recover a b prev do
    let some r := prev[i]? | throw "unknown earlier cut"
    let p := r.pos - (r.pos &&& x)
    let q := r.neg - (r.neg &&& y)
    let u := (p ||| q).log2
    x := x ||| q
    y := y ||| p
    tinted := tinted || r.args.contains "ht"
    useEq := useEq || r.args.contains "eq"
    steps := ("(add " ++ toString u ++ " (c" ++ toString i ++ " " ++ r.args ++ ") ") :: steps
  let args := "s h" ++ (if tinted then " ht" else "") ++ (if useEq then " eq" else "")
  let term := steps.foldl (fun t l => l ++ t ++ ")") "(nil (present s))"
  return ⟨a,b,args,"propagate " ++ term⟩

private meta def rows : Reader (Array Row) := do
  let mut out := #[]
  for _ in [:(← nextNat)] do out := out.push (← row out)
  return out

elab "cohortProof " data:str : command => do
  let .ok raw := unpack data.getString | throwError "malformed digits"
  let .ok (rs,[]) := rows.run raw | throwError "invalid or incomplete propagation data"
  for r in rs, i in [:rs.size] do
    let src := "include " ++ r.args ++ " in\nprivate theorem c" ++ toString i ++
      " : Cut (present s) " ++ toString r.pos ++ " " ++ toString r.neg ++ " := " ++
      r.term ++ " (by decide +kernel)"
    let .ok cmd := Parser.runParserCategory (← getEnv) `command src
      | throwError "cannot parse cut {i}"
    elabCommand cmd

end LeapsInBounds.Proofs.TriangleAdvice
