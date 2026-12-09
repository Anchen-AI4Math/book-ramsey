module

public import Std.Sat.CNF.Basic
public import Init.Omega

@[expose] public section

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

def clauseSat (a : α → Bool) (clause : CNF.Clause α) : Prop := clause.eval a = true

def literalTrue (a : α → Bool) (l : Literal α) : Bool :=
  a l.1 == l.2

def triangleValue (a : α → Bool) (color : Bool) (x y z : α) : Bool :=
  literalTrue a (x, color) && literalTrue a (y, color) && literalTrue a (z, color)

/-- The clause order of the four clauses for one colour in `exact/general.py`. -/
def triangleBlock (color : Bool) (x y z t : α) : CNF α :=
  ⟨#[
    [(x, !color), (y, !color), (z, !color), (t, true)],
    [(t, false), (x, color)],
    [(t, false), (y, color)],
    [(t, false), (z, color)]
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
    clauseSat a ([(previous, false), (current, true)]) := by
  by_cases h : j ≤ trueCount a xs
  · have h' : j ≤ trueCount a (xs ++ [x]) := by
      rw [trueCount_append_one]
      omega
    simp [clauseSat, CNF.Clause.eval, hp, hc, countBit, h, h']
  · simp [clauseSat, CNF.Clause.eval, hp, countBit, h]

/-- The threshold-one increment has no auxiliary bit from the previous prefix. -/
theorem counter_first_sat (a : α → Bool) (xs : List (Literal α)) (x : Literal α)
    (current : α) (hc : a current = countBit a (xs ++ [x]) 1) :
    clauseSat a ([negate x, (current, true)]) := by
  cases hx : literalTrue a x
  · have hneg : a (negate x).1 = (negate x).2 := by
      simpa [literalTrue] using (show literalTrue a (negate x) = true by simp [hx])
    simp [clauseSat, CNF.Clause.eval, hneg]
  · have h : 1 ≤ trueCount a (xs ++ [x]) := by
      rw [trueCount_append_one, hx]
      simp
    simp [clauseSat, CNF.Clause.eval, hc, countBit, h]

/-- A true input advances the threshold by one. -/
theorem counter_increment_sat (a : α → Bool) (xs : List (Literal α)) (x : Literal α)
    (j : Nat) (previous current : α)
    (hp : a previous = countBit a xs j)
    (hc : a current = countBit a (xs ++ [x]) (j + 1)) :
    clauseSat a ([negate x, (previous, false), (current, true)]) := by
  cases hx : literalTrue a x
  · have hneg : a (negate x).1 = (negate x).2 := by
      simpa [literalTrue] using (show literalTrue a (negate x) = true by simp [hx])
    simp [clauseSat, CNF.Clause.eval, hneg]
  · by_cases h : j ≤ trueCount a xs
    · have h' : j + 1 ≤ trueCount a (xs ++ [x]) := by
        rw [trueCount_append_one, hx]
        simpa using h
      simp [clauseSat, CNF.Clause.eval, hc, countBit, h']
    · simp [clauseSat, CNF.Clause.eval, hp, countBit, h]

/-- An input cannot cross a genuine page cap when the previous prefix is already full. -/
theorem counter_overflow_sat (a : α → Bool) (xs : List (Literal α)) (x : Literal α)
    (cap : Nat) (previous : α)
    (hp : a previous = countBit a xs cap)
    (hcap : trueCount a (xs ++ [x]) ≤ cap) :
    clauseSat a ([negate x, (previous, false)]) := by
  cases hx : literalTrue a x
  · have hneg : a (negate x).1 = (negate x).2 := by
      simpa [literalTrue] using (show literalTrue a (negate x) = true by simp [hx])
    simp [clauseSat, CNF.Clause.eval, hneg]
  · have hpast : ¬ cap ≤ trueCount a xs := by
      rw [trueCount_append_one, hx] at hcap
      simp at hcap
      omega
    simp [clauseSat, CNF.Clause.eval, hp, countBit, hpast]


/-- On a spine of the requested colour, a triangle is a page exactly when
its two off-spine edges have that colour. -/
theorem triangleValue_on_spine (a : α → Bool) (color : Bool) (spine x y : α)
    (h : a spine = color) :
    triangleValue a color spine x y = (literalTrue a (x, color) && literalTrue a (y, color)) := by
  simp [triangleValue, literalTrue, h]

/-- A page cap of zero emits one negated unit clause per input. -/
theorem counter_zero_sat (a : α → Bool) (xs : List (Literal α)) (x : Literal α)
    (hx : x ∈ xs) (hcap : trueCount a xs = 0) :
    clauseSat a ([negate x]) := by
  have hz : ¬ literalTrue a x := List.countP_eq_zero.mp hcap x hx
  have hfalse : literalTrue a x = false := by cases ht : literalTrue a x <;> simp_all
  have hneg : literalTrue a (negate x) = true := by simp [hfalse]
  simpa [clauseSat, CNF.Clause.eval, literalTrue] using hneg

/-- The two update clauses at threshold `k+1`, apart from a carry with no
previous counter variable. `i` is the length of the previous prefix. -/
def counterUpdates (bit : Nat → Nat → α) (i k : Nat) (input : Literal α) :
    List (CNF.Clause α) :=
  (if k + 1 ≤ i then [[(bit i (k+1), false), (bit (i+1) (k+1), true)]] else []) ++
    [if k = 0 then [negate input, (bit (i+1) 1, true)]
     else [negate input, (bit i k, false), (bit (i+1) (k+1), true)]]

/-- One iteration of the forward counter, including the overflow clause. -/
def counterRow (bit : Nat → Nat → α) (xs : List (Literal α)) (cap : Nat)
    (i : Fin xs.length) : List (CNF.Clause α) :=
  (if cap ≤ i.val then [[negate xs[i.val], (bit i.val cap, false)]] else []) ++
    (if i.val + 1 < xs.length then
      (List.range (min (i.val+1) cap)).flatMap fun k => counterUpdates bit i.val k xs[i.val]
    else [])

/-- The unrestricted forward `at_most` block from `exact/general.py`,
parameterized by the identifiers used for auxiliary bits. -/
def counterClauses (bit : Nat → Nat → α) (xs : List (Literal α)) (cap : Nat) :
    List (CNF.Clause α) :=
  if xs.length ≤ cap then []
  else if cap = 0 then xs.map fun input => [negate input]
  else (List.finRange xs.length).flatMap (counterRow bit xs cap)

theorem trueCount_take_le (a : α → Bool) (xs : List (Literal α)) (i : Nat) :
    trueCount a (xs.take i) ≤ trueCount a xs := by
  have h : trueCount a (xs.take i) + trueCount a (xs.drop i) = trueCount a xs := by
    unfold trueCount
    rw [← List.countP_append, List.take_append_drop]
  omega

private theorem counter_updates_correct (a : α → Bool) (bit : Nat → Nat → α)
    (xs : List (Literal α)) (cap : Nat) (i : Fin xs.length) (k : Nat)
    (hnext : i.val + 1 < xs.length) (hk : k < min (i.val+1) cap)
    (hbit : ∀ j t, j < xs.length → 1 ≤ t → t ≤ j → t ≤ cap →
      a (bit j t) = countBit a (xs.take j) t)
    (c : CNF.Clause α) (hc : c ∈ counterUpdates bit i.val k xs[i.val]) :
    clauseSat a c := by
  have hk' := Nat.lt_min.mp hk
  have htake := List.take_succ_eq_append_getElem (l := xs) i.isLt
  have hcurrent : a (bit (i.val+1) (k+1)) = countBit a (xs.take i.val ++ [xs[i.val]]) (k+1) := by
    rw [← htake]
    exact hbit _ _ hnext (by omega) (by omega) (by omega)
  rw [counterUpdates, List.mem_append] at hc
  rcases hc with hcarry | hinc
  · split at hcarry
    · rename_i hle
      simp only [List.mem_singleton] at hcarry
      subst c
      exact counter_carry_sat a (xs.take i.val) xs[i.val] (k+1) _ _
        (hbit _ _ i.isLt (by omega) hle (by omega)) hcurrent
    · simp at hcarry
  · simp only [List.mem_singleton] at hinc
    subst c
    by_cases h0 : k = 0
    · subst k
      exact counter_first_sat a (xs.take i.val) xs[i.val] _ hcurrent
    · simp only [if_neg h0]
      exact counter_increment_sat a (xs.take i.val) xs[i.val] k _ _
        (hbit _ _ i.isLt (by omega) (by omega) (by omega)) hcurrent

private theorem counter_row_correct (a : α → Bool) (bit : Nat → Nat → α)
    (xs : List (Literal α)) (cap : Nat) (i : Fin xs.length)
    (hpos : cap ≠ 0) (hcap : trueCount a xs ≤ cap)
    (hbit : ∀ j t, j < xs.length → 1 ≤ t → t ≤ j → t ≤ cap →
      a (bit j t) = countBit a (xs.take j) t)
    (c : CNF.Clause α) (hc : c ∈ counterRow bit xs cap i) :
    clauseSat a c := by
  rw [counterRow, List.mem_append] at hc
  rcases hc with hover | hup
  · split at hover
    · rename_i hle
      simp only [List.mem_singleton] at hover
      subst c
      apply counter_overflow_sat a (xs.take i.val) xs[i.val] cap _
      · exact hbit _ _ i.isLt (by omega) hle (by omega)
      · rw [← List.take_succ_eq_append_getElem i.isLt]
        exact Nat.le_trans (trueCount_take_le a xs (i.val+1)) hcap
    · simp at hover
  · split at hup
    · rename_i hnext
      obtain ⟨k, hk, hc⟩ := List.mem_flatMap.mp hup
      exact counter_updates_correct a bit xs cap i k hnext (List.mem_range.mp hk) hbit c hc
    · simp at hup

/-- A single assignment using the actual prefix counts satisfies the complete
forward counter whenever the original inputs respect the cap. -/
theorem counterClauses_sat (a : α → Bool) (bit : Nat → Nat → α)
    (xs : List (Literal α)) (cap : Nat) (hcap : trueCount a xs ≤ cap)
    (hbit : ∀ j t, j < xs.length → 1 ≤ t → t ≤ j → t ≤ cap →
      a (bit j t) = countBit a (xs.take j) t) :
    CNF.Sat a ⟨(counterClauses bit xs cap).toArray⟩ := by
  unfold CNF.Sat CNF.eval
  rw [Array.all_eq_true_iff_forall_mem]
  intro c hc
  have hm : c ∈ counterClauses bit xs cap := by simpa using hc
  unfold counterClauses at hm
  split at hm
  · simp at hm
  · split at hm
    · rename_i h0
      obtain ⟨input, hin, rfl⟩ := List.mem_map.mp hm
      exact counter_zero_sat a xs input hin (by omega)
    · rename_i hpos
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hm
      exact counter_row_correct a bit xs cap i hpos hcap hbit c hi

def liftInputs (xs : List (Literal α)) : List (Literal (α ⊕ (Nat × Nat))) :=
  xs.map fun input => (Sum.inl input.1, input.2)

/-- The input and counter-variable namespaces are disjoint, so this assignment
always preserves the given input values. -/
def counterAssignment (a : α → Bool) (xs : List (Literal α)) : α ⊕ (Nat × Nat) → Bool
  | .inl v => a v
  | .inr (i, j) => countBit a (xs.take i) j

@[simp] theorem counterAssignment_preserves (a : α → Bool) (xs : List (Literal α)) (v : α) :
    counterAssignment a xs (.inl v) = a v := rfl

theorem trueCount_liftInputs (a : α → Bool) (xs ys : List (Literal α)) :
    trueCount (counterAssignment a xs) (liftInputs ys) = trueCount a ys := by
  simp only [trueCount, liftInputs, List.countP_map]
  rfl

/-- Explicit satisfiability extension for fresh counter variables. -/
theorem freshCounter_sat (a : α → Bool) (xs : List (Literal α)) (cap : Nat)
    (hcap : trueCount a xs ≤ cap) :
    CNF.Sat (counterAssignment a xs)
      ⟨(counterClauses (fun i j => .inr (i, j)) (liftInputs xs) cap).toArray⟩ := by
  apply counterClauses_sat
  · simpa only [trueCount_liftInputs] using hcap
  · intro i j _ _ _ _
    change countBit a (xs.take i) j =
      countBit (counterAssignment a xs) ((liftInputs xs).take i) j
    rw [show (liftInputs xs).take i = liftInputs (xs.take i) by simp [liftInputs, List.map_take]]
    simp only [countBit, trueCount_liftInputs]
end RamseyCNF
