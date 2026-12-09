import Std.Sat.CNF.Sat

/-!
# Local CNF semantics for book-Ramsey colourings

Edge literals are true for red. In the archived formulas each monochromatic
triangle is represented by four clauses, and page upper bounds use a forward
sequential counter. The lemmas below construct satisfying values for these
clauses from edge colours and exact counts of true literals in each prefix.
-/

namespace RamseyCNF

open Std.Sat

variable {α : Type}

def literalTrue (a : α → Bool) (l : Literal α) : Bool :=
  a l.1 == l.2

def triangleValue (a : α → Bool) (color : Bool) (x y z : α) : Bool :=
  literalTrue a (x, color) && literalTrue a (y, color) && literalTrue a (z, color)

/-- The clause order of the four clauses for one colour in `exact/general.py`. -/
def triangleBlock (color : Bool) (x y z t : α) : CNF α :=
  ⟨#[
    CNF.Clause.ofLiterals [(x, !color), (y, !color), (z, !color), (t, true)],
    CNF.Clause.ofLiterals [(t, false), (x, color)],
    CNF.Clause.ofLiterals [(t, false), (y, color)],
    CNF.Clause.ofLiterals [(t, false), (z, color)]
  ]⟩

theorem triangleBlock_sat_iff (a : α → Bool) (color : Bool) (x y z t : α) :
    CNF.Sat a (triangleBlock color x y z t) ↔ a t = triangleValue a color x y z := by
  cases color <;> cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    cases ht : a t <;> simp [CNF.Sat, CNF.eval, CNF.Clause.eval, triangleBlock,
      triangleValue, literalTrue, hx, hy, hz, ht]

/-- The chosen red and blue triangle values satisfy all eight clauses. -/
theorem redBlueTriangle_sat (a : α → Bool) (x y z red blue : α)
    (hr : a red = triangleValue a true x y z)
    (hb : a blue = triangleValue a false x y z) :
    CNF.Sat a (triangleBlock true x y z red ++ triangleBlock false x y z blue) := by
  have r := (triangleBlock_sat_iff a true x y z red).2 hr
  have b := (triangleBlock_sat_iff a false x y z blue).2 hb
  unfold CNF.Sat at r b ⊢
  rw [CNF.eval_append, r, b]
  rfl

def trueCount (a : α → Bool) (xs : List (Literal α)) : Nat :=
  xs.countP (literalTrue a)

theorem trueCount_append_one (a : α → Bool) (xs : List (Literal α)) (x : Literal α) :
    trueCount a (xs ++ [x]) = trueCount a xs + (if literalTrue a x then 1 else 0) := by
  simp [trueCount, List.countP_cons]

def countBit (a : α → Bool) (xs : List (Literal α)) (threshold : Nat) : Bool :=
  decide (threshold ≤ trueCount a xs)

def negate (x : Literal α) : Literal α := (x.1, !x.2)

@[simp] theorem literalTrue_negate (a : α → Bool) (x : Literal α) :
    literalTrue a (negate x) = !literalTrue a x := by
  rcases x with ⟨v, p⟩
  cases p <;> cases h : a v <;> simp [literalTrue, negate, h]

/-- A prefix bit that is already true stays true after one input is added. -/
theorem counter_carry_sat (a : α → Bool) (xs : List (Literal α)) (x : Literal α)
    (j : Nat) (previous current : α)
    (hp : a previous = countBit a xs j)
    (hc : a current = countBit a (xs ++ [x]) j) :
    CNF.Clause.Sat a (CNF.Clause.ofLiterals [(previous, false), (current, true)]) := by
  by_cases h : j ≤ trueCount a xs
  · have h' : j ≤ trueCount a (xs ++ [x]) := by
      rw [trueCount_append_one]
      omega
    simp [CNF.Clause.Sat, CNF.Clause.eval, hp, hc, countBit, h, h']
  · simp [CNF.Clause.Sat, CNF.Clause.eval, hp, countBit, h]

/-- The threshold-one increment has no auxiliary bit from the previous prefix. -/
theorem counter_first_sat (a : α → Bool) (xs : List (Literal α)) (x : Literal α)
    (current : α) (hc : a current = countBit a (xs ++ [x]) 1) :
    CNF.Clause.Sat a (CNF.Clause.ofLiterals [negate x, (current, true)]) := by
  cases hx : literalTrue a x
  · have hneg : a (negate x).1 = (negate x).2 := by
      simpa [literalTrue] using (show literalTrue a (negate x) = true by simp [hx])
    simp [CNF.Clause.Sat, CNF.Clause.eval, hneg]
  · have h : 1 ≤ trueCount a (xs ++ [x]) := by
      rw [trueCount_append_one, hx]
      simp
    simp [CNF.Clause.Sat, CNF.Clause.eval, hc, countBit, h]

/-- A true input advances the threshold by one. -/
theorem counter_increment_sat (a : α → Bool) (xs : List (Literal α)) (x : Literal α)
    (j : Nat) (previous current : α)
    (hp : a previous = countBit a xs j)
    (hc : a current = countBit a (xs ++ [x]) (j + 1)) :
    CNF.Clause.Sat a (CNF.Clause.ofLiterals [negate x, (previous, false), (current, true)]) := by
  cases hx : literalTrue a x
  · have hneg : a (negate x).1 = (negate x).2 := by
      simpa [literalTrue] using (show literalTrue a (negate x) = true by simp [hx])
    simp [CNF.Clause.Sat, CNF.Clause.eval, hneg]
  · by_cases h : j ≤ trueCount a xs
    · have h' : j + 1 ≤ trueCount a (xs ++ [x]) := by
        rw [trueCount_append_one, hx]
        simpa using h
      simp [CNF.Clause.Sat, CNF.Clause.eval, hc, countBit, h']
    · simp [CNF.Clause.Sat, CNF.Clause.eval, hp, countBit, h]

/-- An input cannot cross a genuine page cap when the previous prefix is already full. -/
theorem counter_overflow_sat (a : α → Bool) (xs : List (Literal α)) (x : Literal α)
    (cap : Nat) (previous : α)
    (hp : a previous = countBit a xs cap)
    (hcap : trueCount a (xs ++ [x]) ≤ cap) :
    CNF.Clause.Sat a (CNF.Clause.ofLiterals [negate x, (previous, false)]) := by
  cases hx : literalTrue a x
  · have hneg : a (negate x).1 = (negate x).2 := by
      simpa [literalTrue] using (show literalTrue a (negate x) = true by simp [hx])
    simp [CNF.Clause.Sat, CNF.Clause.eval, hneg]
  · have hpast : ¬ cap ≤ trueCount a xs := by
      rw [trueCount_append_one, hx] at hcap
      simp at hcap
      omega
    simp [CNF.Clause.Sat, CNF.Clause.eval, hp, countBit, hpast]


/-- On a spine of the requested colour, a triangle is a page exactly when
its two off-spine edges have that colour. -/
theorem triangleValue_on_spine (a : α → Bool) (color : Bool) (spine x y : α)
    (h : a spine = color) :
    triangleValue a color spine x y = (literalTrue a (x, color) && literalTrue a (y, color)) := by
  simp [triangleValue, literalTrue, h]

/-- A page cap of zero emits one negated unit clause per input. -/
theorem counter_zero_sat (a : α → Bool) (xs : List (Literal α)) (x : Literal α)
    (hx : x ∈ xs) (hcap : trueCount a xs = 0) :
    CNF.Clause.Sat a (CNF.Clause.ofLiterals [negate x]) := by
  have hz : ¬ literalTrue a x := List.countP_eq_zero.mp hcap x hx
  have hfalse : literalTrue a x = false := by cases ht : literalTrue a x <;> simp_all
  have hneg : literalTrue a (negate x) = true := by simp [hfalse]
  simpa [CNF.Clause.Sat, CNF.Clause.eval, literalTrue] using hneg
end RamseyCNF
