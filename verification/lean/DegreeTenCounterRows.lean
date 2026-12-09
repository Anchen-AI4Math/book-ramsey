import DegreeTenSharedPrefix

open Std.Sat RamseyCNF
open LeapsInBounds.BookRamsey.Certificate

namespace LeapsInBounds.BookRamsey.DegreeTenRange.Rows

/-- The upper counter uses positive degree flags and the lower one their negations. -/
def inputs (upper : Bool) : List (Literal Key) :=
  if upper then flags.map liftOld else (flags.map liftOld).map negate

def cap (i : Fin 6) (upper : Bool) : Nat :=
  if upper then (degreeTenInterval i).2 - 1 else 24 - ((degreeTenInterval i).1 - 1)

def bit (upper : Bool) : Nat → Nat → Key := if upper then Key.upper else Key.lower

/-- An index below the constant-width part lies in one of the short initial rows. -/
private def shortRow (upper : Bool) : Nat → Nat → Nat → Key
  | 0, j, offset => bit upper j (offset + 1)
  | fuel+1, j, offset =>
    if offset < j then bit upper j (offset + 1)
    else shortRow upper fuel (j + 1) (offset - j)

/-- The first rows have widths 1,2,...,k-1; subsequent rows have width k. -/
def inCounter (upper : Bool) (k offset : Nat) : Key :=
  let firstFull := k * (k - 1) / 2
  if offset < firstFull then shortRow upper 23 1 offset
  else
    let rest := offset - firstFull
    bit upper (k + rest / k) (rest % k + 1)

/-- The first counter allocates no auxiliaries when its cap covers all 24 inputs. -/
def number (i : Fin 6) (v : Nat) : Key :=
  if v < cutoff then .old v else
    let k := cap i true
    let upperSize := if 24 ≤ k then 0 else k * (47 - k) / 2
    let offset := v - cutoff
    if offset < upperSize then inCounter true k offset
    else inCounter false (cap i false) (offset - upperSize)

theorem fixes_old (i : Fin 6) (v : Nat) (h : v < cutoff) : number i v = .old v := by
  simp [number, h]

abbrev Position := Bool × Nat

def sidePositions (i : Fin 6) (upper : Bool) : List Position :=
  if (inputs upper).length ≤ cap i upper then [] else
    (List.finRange (inputs upper).length).map (fun j => (upper, j.val))

def positions (i : Fin 6) : List Position := sidePositions i true ++ sidePositions i false

def semanticRow (i : Fin 6) (p : Position) : List (CNF.Clause Key) :=
  if h : p.2 < (inputs p.1).length then
    counterRow (bit p.1) (inputs p.1) (cap i p.1) ⟨p.2, h⟩
  else []

private theorem side_covers (i : Fin 6) (upper : Bool) :
    (sidePositions i upper).flatMap (semanticRow i) =
      counterClauses (bit upper) (inputs upper) (cap i upper) := by
  have nz : cap i upper ≠ 0 := (by decide : ∀ j : Fin 6, ∀ b : Bool, cap j b ≠ 0) i upper
  by_cases inactive : (inputs upper).length ≤ cap i upper
  · simp [sidePositions, counterClauses, inactive]
  · simp only [sidePositions, counterClauses, if_neg inactive, if_neg nz, List.flatMap_map]
    apply congrArg (fun f => (List.finRange (inputs upper).length).flatMap f)
    funext j
    simp [semanticRow, j.isLt]

/-- This equality also fixes the order of the two counters and of every input position. -/
theorem positions_cover (i : Fin 6) : (positions i).flatMap (semanticRow i) = template i := by
  rw [positions, List.flatMap_append, side_covers, side_covers]
  rfl

/-- Numbered clauses are taken from the archive; the position specifies their semantic target. -/
structure CheckedRow (i : Fin 6) where
  position : Position
  raw : List (CNF.Clause Nat)
  checked : raw.map (CNF.Clause.relabel (number i)) = semanticRow i position

private theorem concatenate {i : Fin 6} (rows : List (CheckedRow i)) :
    (rows.flatMap CheckedRow.raw).map (CNF.Clause.relabel (number i)) =
      (rows.map CheckedRow.position).flatMap (semanticRow i) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, r.checked, ih]

theorem checked_suffix {i : Fin 6} (rows : List (CheckedRow i))
    (order : rows.map CheckedRow.position = positions i) :
    (rows.flatMap CheckedRow.raw).map (CNF.Clause.relabel (number i)) = template i := by
  rw [concatenate, order, positions_cover]

#print axioms checked_suffix
end LeapsInBounds.BookRamsey.DegreeTenRange.Rows
