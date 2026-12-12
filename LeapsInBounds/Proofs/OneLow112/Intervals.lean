module
public import LeapsInBounds.Proofs.OneLow112.Rebuild
public meta import Lean

public section
namespace LeapsInBounds.Proofs.OneLow112.Packed.Advice
open Lean Elab Command

private meta def num (v : Nat) : TSyntax `num := ⟨Syntax.mkNumLit (toString v)⟩

private meta def ns (xs : List Nat) : CommandElabM (TSyntax `term) := do
  let ys := xs.toArray.map num
  `([$[$ys:num],*])

/-- Break large computations into independently checked frontiers. The
split list is a performance hint. The branch theorem checks every fan. -/
private meta def emit (tag : String) (splits : Array Nat) (fuel r : Nat) (acc : List Nat) :
    CommandElabM Ident := do
  let name := mkIdent (Name.mkSimple tag)
  let m := num (16-acc.length)
  let z := num r
  let a ← ns acc
  let xs := acc.toArray.map num
  let mut proof ← `(terminal (t := rebuiltPlan $z:num [$[$xs:num],*]) (by decide +kernel))
  match fuel with
  | 0 => pure ()
  | f+1 =>
    if splits.contains r then
      let (p,k) := pivot r
      let mut tail ← `((show Frontier index112 $(num (16-acc.length-k)):num [] by simp [Frontier]))
      let mut fanList := #[]
      for (j,s,b) in (fan p k 0 0 r acc).reverse do
        let child ← emit (tag ++ "_" ++ toString j) splits f s b
        tail ← `(extend $child $tail)
        fanList := fanList.push (← `(($(num s):num, $(← ns b))))
      let items := fanList.reverse
      proof ← `(branch (p := $(num p):num) (k := $(num k):num) (xs := [$items,*])
        (by decide +kernel) $tail)
  elabCommand (← `(theorem $name : Branch index112 $m:num $z:num $a := $proof))
  return name

elab "coverInterval " id:ident lo:num len:num "[" splits:num,* "]" : command => do
  let ds := (rowCodes.extract lo.getNat (lo.getNat + len.getNat)).toList.map unpackRow
  unless ds.length == len.getNat do throwError "incorrect number of deficit vectors"
  let mut result ← `((show ∀ d ∈ ([] : List (List ℕ)), Indexed d by simp))
  for d in ds.reverse do
    let r := initial d
    let h ← emit (id.getId.toString ++ "_" ++ toString r)
      (splits.getElems.map (·.getNat)) 16 r []
    let dsyn ← ns d
    result ← `(cons_indexed (show Indexed $dsyn from indexed_of_branch $h) $result)
  elabCommand (← `(theorem $id : ∀ d ∈ (surv828.drop $lo:num).take $len:num, Indexed d :=
    $result))

end LeapsInBounds.Proofs.OneLow112.Packed.Advice
