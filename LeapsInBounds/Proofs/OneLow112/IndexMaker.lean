module
public import LeapsInBounds.Proofs.OneLow112.IndexParser
public import LeapsInBounds.Proofs.OneLow112.Menus
public meta import Lean

public section
namespace LeapsInBounds.Proofs.OneLow112.Packed.Advice
open Lean Elab Command

/-! Compute the sorted representative table once during elaboration.
Missing keys fail the checked coverage tests. Surplus or reordered keys
still have to match the projection of the checked certificate tree. -/
private meta def collect (fuel r : Nat) (acc : List Nat) (out : Std.HashSet Nat) :
    Std.HashSet Nat := Id.run do
  if acc.length == 16 then
    let t := label acc
    let xs := (acc.map (fun m => (perms[t]!)[m]!)).mergeSort
    return out.insert (xs.foldl (fun z x => z*256+x) 0)
  match fuel with
  | 0 => return out
  | f+1 =>
    let (p,k) := pivot r
    if k == 0 then return out
    let mut res := out
    for (_,s,a) in fan p k 0 0 r acc do
      res := collect f s a res
    return res

private meta def shape (keys : Array Nat) (fuel start len : Nat) : String := Id.run do
  match fuel with
  | 0 => return "-"
  | f+1 =>
    if len == 0 then return "-"
    let pivot := start+len/2
    let key := keys[pivot]!
    let hex := "0123456789abcdef".toList.toArray
    let mut s := ""
    for j in [:32] do s := s.push hex[(key >>> (4*(31-j)))%16]!
    return s ++ shape keys f start (len/2) ++ shape keys f (pivot+1) (len-len/2-1)

elab "regenerateBlocks " "[" sizes:num,* "]" : command => do
  let mut out : Std.HashSet Nat := {}
  for c in rowCodes do
    out := collect 16 (initial (unpackRow c)) [] out
  let keys := out.toArray.qsort (· < ·)
  unless keys.size == 16113 do throwError "unexpected representative count {keys.size}"
  let mut start := 0
  for n in sizes.getElems, i in [:64] do
    let name := mkIdent (Name.mkSimple ((if i < 10 then "block0" else "block") ++ toString i))
    let data := Syntax.mkStrLit (shape keys 16 start n.getNat)
    elabCommand (← `(def $name : BTree (List ℕ) := keyIndex $data:str))
    start := start + n.getNat + 1
  unless start == keys.size + 1 do throwError "incorrect block sizes"

end LeapsInBounds.Proofs.OneLow112.Packed.Advice
