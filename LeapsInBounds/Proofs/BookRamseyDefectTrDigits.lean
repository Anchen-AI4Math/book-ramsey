module
public meta import Lean

public section
namespace LeapsInBounds.Proofs.TriangleAdvice

/-- Little-endian unsigned integers with five payload bits per character. -/
meta def unpack (s : String) : Except String (List Nat) := do
  let mut out := []
  let mut n := 0
  let mut bits := 0
  for c in s.toList do
    let x := c.toNat
    let d := if 65 ≤ x && x ≤ 90 then x - 65 else
      if 97 ≤ x && x ≤ 122 then x - 71 else
      if 48 ≤ x && x ≤ 57 then x + 4 else
      if c == '-' then 62 else if c == '_' then 63 else 64
    if d == 64 then throw "invalid digit"
    n := n + ((d % 32) <<< bits)
    if d < 32 then
      out := n :: out
      bits := 0
      n := 0
    else bits := bits + 5
  if bits != 0 then throw "unfinished integer"
  return out.reverse

meta abbrev Reader := StateT (List Nat) (Except String)

meta def nextNat : Reader Nat := do
  let x :: xs ← get | throw "truncated data"
  set xs
  return x

meta def many (n : Nat) : Reader (List Nat) := do
  let mut xs := []
  for _ in [:n] do xs := (← nextNat) :: xs
  return xs.reverse

end LeapsInBounds.Proofs.TriangleAdvice
