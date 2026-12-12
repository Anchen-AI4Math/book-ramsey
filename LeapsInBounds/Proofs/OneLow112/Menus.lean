module
public meta import Lean
public import LeapsInBounds.Proofs.OneLow112.RowCodes

public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open Lean Elab

/-! Deterministic advice shared by the key and plan elaborators. -/
namespace Advice

meta def pairs : List (Nat × Nat) :=
  (List.range 8).flatMap fun i => ((List.range 8).filter (i < ·)).map (i, ·)

meta def triples : Array (Array (Nat × Nat)) := Id.run do
  let mut out := Array.replicate 28 #[]
  for i in [:8] do
    for j in [i+1:8] do
      for k in [j+1:8] do
        let m := 2^i + 2^j + 2^k
        let ps := [pairs.idxOf (i,j), pairs.idxOf (i,k), pairs.idxOf (j,k)]
        let w := ps.foldl (fun z p => z + (1 <<< (5*p))) 0
        for p in ps do out := out.modify p (·.push (m,w))
  return out

meta def perms : Array (Array Nat) := Id.run do
  return (Array.range 16).map fun t =>
    (Array.range 256).map fun m =>
      (List.range 8).foldl (fun z i =>
        if m.testBit i then z + (1 <<< (((if t < 8 then i else 8-i) + t) % 8)) else z) 0

meta def label (ms : List Nat) : Nat := Id.run do
  let mut best := [256]
  let mut win := 0
  for t in [:16] do
    let key := (ms.map (fun m => (perms[t]!)[m]!)).mergeSort
    if key < best then
      win := t
      best := key
  return win

meta def available (r : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [:28] do
    if (r >>> (5*i)) % 32 != 0 then v := v ||| (1 <<< (5*i))
  return v

meta def pivot (r : Nat) : Nat × Nat := Id.run do
  let v := available r
  let mut best := 7
  let mut ans := (0,0)
  for i in [:28] do
    let k := (r >>> (5*i)) % 32
    if k == 0 then continue
    let cnt := (triples[i]!.filter fun mw => v &&& mw.2 == mw.2).size
    if cnt < best || (cnt == best && k > ans.2) then
      best := cnt
      ans := (i,k)
      if cnt == 0 then break
  return ans

meta def fan (p : Nat) : Nat → Nat → Nat → Nat → List Nat → Array (Nat × Nat × List Nat)
  | 0, _, code, r, acc => #[(code,r,acc)]
  | k+1, lo, code, r, acc => Id.run do
    let v := available r
    let mut out := #[]
    for (m,w) in triples[p]! do
      if lo ≤ m && v &&& w == w then
        out := out ++ fan p k m (code*256+m) (r-w) (m::acc)
    return out



meta def initial (d : List Nat) : Nat := Id.run do
  let mut r := 0
  for (i,j) in pairs, v in d, p in [:28] do
    let cap := min 3 (min (j-i) (8-j+i))
    r := r + ((cap-v) <<< (5*p))
  return r

end Advice
end LeapsInBounds.Proofs.OneLow112.Packed
