module
public import LeapsInBounds.Proofs.OneLow112.Tree
public meta import Lean
public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open Lean Elab Term

/-- A compact syntax for literal binary search trees. Only constructs data.
The shape and every entry are checked against the Stage C projection in Lean. -/
private meta def readKeys (a : Array Char) (i fuel : Nat) : TermElabM (Expr × Nat) := do
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  if a[i]? == some '-' then
    return (mkApp (mkConst ``BTree.empty [.zero]) ty, i+1)
  match fuel with
  | 0 => throwError "index too deep"
  | fuel+1 =>
    let mut xs := #[]
    for k in [:16] do
      let mut x := 0
      for j in [:2] do
        let some c := a[i+2*k+j]? | throwError "short mask"
        unless c.isDigit || ('a' ≤ c && c ≤ 'f') do throwError "invalid hex"
        x := x*16 + if c.isDigit then c.toNat-48 else c.toNat-87
      xs := xs.push (mkNatLit x)
    let v ← Lean.Meta.mkListLit (mkConst ``Nat) xs.toList
    let (l,k) ← readKeys a (i+32) fuel
    let (r,j) ← readKeys a k fuel
    return (mkApp4 (mkConst ``BTree.node [.zero]) ty l v r,j)

elab "keyIndex " data:str : term => do
  let a := data.getString.toList.toArray
  let (e,j) ← readKeys a 0 24
  unless j == a.size do throwError "trailing key data"
  return e
end LeapsInBounds.Proofs.OneLow112.Packed
