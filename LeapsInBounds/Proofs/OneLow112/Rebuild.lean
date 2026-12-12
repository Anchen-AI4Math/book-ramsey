module
public import LeapsInBounds.Proofs.OneLow112.Frontier
public meta import Lean
public import LeapsInBounds.Proofs.OneLow112.Menus

public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open Lean Elab

/-! Regenerate pivot advice at elaboration. Only a literal Plan is produced.
A wrong pivot or a missing child must still pass the original bulk checker. -/
namespace Advice

meta def planTy := mkConst ``Plan
meta def pairTy := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Nat) planTy

meta def build (fuel r : Nat) (acc : List Nat) : Term.TermElabM Expr := do
  let mut kids := #[]
  let mut p := 0
  match fuel with
  | 0 => p := label acc
  | f+1 =>
    if acc.length == 16 then p := label acc
    else
      let (i,k) := pivot r
      if k == 0 then throwError "empty residual before the last level"
      p := i
      for (j,s,a) in fan p k 0 0 r acc do
        let child ← build f s a
        kids := kids.push (mkApp4 (mkConst ``Prod.mk [.zero,.zero])
          (mkConst ``Nat) planTy (mkNatLit j) child)
  return mkApp2 (mkConst ``Plan.node) (mkNatLit p) (← Lean.Meta.mkListLit pairTy kids.toList)

elab "rebuiltPlan " r:num "[" xs:num,* "]" : term =>
  build 16 r.getNat (xs.getElems.toList.map (·.getNat))

end Advice
end LeapsInBounds.Proofs.OneLow112.Packed
