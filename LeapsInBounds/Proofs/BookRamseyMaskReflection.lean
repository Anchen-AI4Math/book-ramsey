module

public import LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Reflection of the attachment certificate to `Nat` bitmasks

`BookRamseyCanonicalProfiles.CanonicalSeparating d cs t` quantifies over the
`2 ^ d` attachment masks of a canonical profile.  Stated with `Finset` values the
kernel reduction of that quantifier is far too slow to be useful, so this module
reflects it to `Nat` bitmasks:

* `bitsOf m` encodes a mask `m : Finset (Fin d)` as a natural number whose bit
  `i` is set exactly when `i ∈ m`; `testBit_bitsOf` proves the round trip and
  `bitsOf_lt` proves that the encoding lands below `2 ^ d`.  The encoding itself
  is only used in proofs, so it is `noncomputable`; every function that the
  reflected statement evaluates is computable.
* `sumAux` and `countAux` are the finite sums `f 0 + ⋯ + f (n-1)`, defined by
  structural recursion on `n`, so that the kernel reduces them without any
  `Multiset` machinery.
* `allowedMaskB d cs x` is a `Bool`-valued admissibility test on a bitmask, and
  `allowedCanon_iff_maskB` proves that it is equivalent to `allowedCanon`.
* `chargeB` and `budgetB` are the reflected charge and budget, with
  `chargeCanon_eq_chargeB` and `budgetCanon_eq_budgetB`.
* `canonicalSeparating_of_mask_reflection` turns a statement over the bitmasks
  below `2 ^ d`, phrased with `List.all` so that a `decide` call can check it,
  into `CanonicalSeparating d cs t`.

The reflected statement is the one the per-profile certificate modules of the
enumeration use; it is a finite `Nat` computation with no `Finset` anywhere in
the evaluated term.
-/

namespace LeapsInBounds.Proofs.BookRamseyMaskReflection

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles

/-! ### Bitmask encoding of an attachment mask -/

/-- Fold a list of `Fin d` into a bitmask, setting bit `i` for every `i` in the
list. -/
def bitOrFold {d : ℕ} (l : List (Fin d)) : ℕ :=
  l.foldr (fun j acc => 2 ^ j.val ||| acc) 0

/-- The bitmask of a mask `m : Finset (Fin d)`: bit `i` is set exactly when
`i ∈ m`.  This is only used inside proofs, so it is `noncomputable`. -/
noncomputable def bitsOf {d : ℕ} (m : Finset (Fin d)) : ℕ := bitOrFold m.toList

theorem testBit_bitOrFold {d : ℕ} (l : List (Fin d)) (i : ℕ) :
    (bitOrFold l).testBit i = decide (i ∈ l.map Fin.val) := by
  unfold bitOrFold
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldr_cons, Nat.testBit_or, ih, List.map_cons, List.mem_cons,
      Nat.testBit_two_pow]
    by_cases hij : i = j.val
    · subst hij
      simp
    · have hji : j.val ≠ i := fun h => hij h.symm
      simp [hij, hji]

theorem testBit_bitsOf {d : ℕ} (m : Finset (Fin d)) (i : Fin d) :
    (bitsOf m).testBit i.val = decide (i ∈ m) := by
  unfold bitsOf
  rw [testBit_bitOrFold]
  simp only [List.mem_map, decide_eq_decide, Finset.mem_toList]
  constructor
  · rintro ⟨j, hj, hji⟩
    rwa [Fin.ext hji] at hj
  · intro hi
    exact ⟨i, hi, rfl⟩

theorem testBit_bitsOf_iff {d : ℕ} (m : Finset (Fin d)) (i : Fin d) :
    (bitsOf m).testBit i.val = true ↔ i ∈ m := by
  rw [testBit_bitsOf, decide_eq_true_eq]

theorem testBit_bitsOf_false_iff {d : ℕ} (m : Finset (Fin d)) (i : Fin d) :
    (bitsOf m).testBit i.val = false ↔ i ∉ m := by
  rw [testBit_bitsOf, decide_eq_false_iff_not]

theorem testBit_bitsOf_of_ge {d : ℕ} (m : Finset (Fin d)) {j : ℕ} (hj : d ≤ j) :
    (bitsOf m).testBit j = false := by
  unfold bitsOf
  rw [testBit_bitOrFold]
  simp only [List.mem_map, decide_eq_false_iff_not, not_exists, not_and]
  intro i _ hij
  exact absurd hij (Nat.ne_of_lt (lt_of_lt_of_le i.isLt hj))

theorem bitsOf_lt {d : ℕ} (m : Finset (Fin d)) : bitsOf m < 2 ^ d := by
  refine Nat.lt_of_testBit d (testBit_bitsOf_of_ge m le_rfl) Nat.testBit_two_pow_self ?_
  intro j hj
  rw [Nat.testBit_two_pow_of_ne (Nat.ne_of_lt hj)]
  exact testBit_bitsOf_of_ge m (le_of_lt hj)

/-! ### Boolean helpers -/

theorem not_eq_true_of_false {b : Bool} (h : b = false) : (!b) = true := by
  cases h
  rfl

theorem false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · cases h

/-! ### Finite sums by structural recursion -/

/-- `f 0 + f 1 + ⋯ + f (n-1)`, defined by structural recursion on `n` so that the
kernel reduces it without any `Multiset` machinery. -/
def sumAux (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => f n + sumAux f n

theorem sumAux_eq_sum_range (f : ℕ → ℤ) (n : ℕ) :
    sumAux f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [sumAux]
  | succ n ih => rw [sumAux, Finset.sum_range_succ, ih, add_comm]

/-- The number of `j < n` with `f j = true`. -/
def countAux (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (if f n then 1 else 0) + countAux f n

theorem countAux_eq_sum_range (f : ℕ → Bool) (n : ℕ) :
    countAux f n = ∑ j ∈ Finset.range n, if f j then (1 : ℕ) else 0 := by
  induction n with
  | zero => simp [countAux]
  | succ n ih => rw [countAux, Finset.sum_range_succ, ih, add_comm]

theorem sum_range_eq_sum_fin (d : ℕ) {β : Type} [AddCommMonoid β] (f : ℕ → β) :
    (∑ j ∈ Finset.range d, f j) = ∑ i : Fin d, f i.val :=
  (Fin.sum_univ_eq_sum_range f d).symm

theorem sum_fin_eq_sumAux {d : ℕ} (f : ℕ → ℤ) :
    (∑ i : Fin d, f i.val) = sumAux f d :=
  (Fin.sum_univ_eq_sum_range f d).trans (sumAux_eq_sum_range f d).symm

theorem sum_finset_eq_sum_fin {d : ℕ} {β : Type} [AddCommMonoid β]
    (s : Finset (Fin d)) (g : Fin d → β) :
    (∑ j ∈ s, g j) = ∑ j : Fin d, if j ∈ s then g j else 0 := by
  have h : (∑ j ∈ s, g j) = ∑ j ∈ (Finset.univ : Finset (Fin d)), (if j ∈ s then g j else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h]

/-! ### The reflected invariants -/

/-- Reflected red degree of the vertex `i`. -/
def dcanonB (d : ℕ) (cs : List Comp) (i : ℕ) : ℤ :=
  sumAux (fun j => canonAdjAux cs 0 i j) d

/-- Reflected number of common red neighbours of `i` and `j`. -/
def ccanB (d : ℕ) (cs : List Comp) (i j : ℕ) : ℤ :=
  sumAux (fun x => canonAdjAux cs 0 i x * canonAdjAux cs 0 x j) d

/-- Reflected capacity of the term at `(i, j)`. -/
def termCapB (d : ℕ) (cs : List Comp) (i j : ℕ) : ℤ :=
  if i = j then (d : ℤ) - 1 - dcanonB d cs i
  else if canonAdjAux cs 0 i j = 1 then 1 - ccanB d cs i j
  else 9 - ((d : ℤ) - 2 - dcanonB d cs i - dcanonB d cs j + ccanB d cs i j)

/-- Reflected satisfaction of the term at `(i, j)` by the bitmask `x`. -/
def termSatB (cs : List Comp) (x i j : ℕ) : ℤ :=
  if i = j then (if x.testBit i then 1 else 0)
  else if canonAdjAux cs 0 i j = 1 then (if x.testBit i && x.testBit j then 1 else 0)
  else (if !x.testBit i && !x.testBit j then 1 else 0)

/-- Reflected charge of the bitmask `x`. -/
def chargeB (d : ℕ) (cs : List Comp) (wtN : ℕ → ℕ → ℕ) (x : ℕ) : ℤ :=
  sumAux (fun i => sumAux (fun j => (wtN i j : ℤ) * termSatB cs x i j) d) d

/-- Reflected budget of the weighting `wtN`. -/
def budgetB (d : ℕ) (cs : List Comp) (wtN : ℕ → ℕ → ℕ) : ℤ :=
  sumAux (fun i => sumAux (fun j => (wtN i j : ℤ) * termCapB d cs i j) d) d

/-- Reflected size of the mask `x`. -/
def popB (d x : ℕ) : ℕ :=
  countAux (fun j => x.testBit j) d

/-- Reflected number of vertices outside the mask, other than `i`, that are blue
adjacent to `i` inside the profile. -/
def blueCapB (d : ℕ) (cs : List Comp) (x i : ℕ) : ℕ :=
  countAux (fun j => decide (j ≠ i ∧ x.testBit j = false ∧ canonAdjAux cs 0 i j = 0)) d

/-- **The reflected admissibility test.** -/
def allowedMaskB (d : ℕ) (cs : List Comp) (x : ℕ) : Bool :=
  decide ((popB d x : ℤ) + max 0 (14 - (d : ℤ)) ≤ (d : ℤ)) &&
  (List.range d).all (fun i => x.testBit i || decide (blueCapB d cs x i ≤ 9)) &&
  (List.range d).all (fun i =>
    (List.range d).all (fun j =>
      decide (i = j) || decide (¬(termCapB d cs i j ≤ 0)) ||
        decide (termSatB cs x i j ≤ 0)))

/-! ### The bridges -/

theorem dcanon_eq_dcanonB {d : ℕ} (cs : List Comp) (i : Fin d) :
    dcanon d cs i = dcanonB d cs i.val := by
  unfold dcanon dcanonB canonAdj
  exact sum_fin_eq_sumAux (fun j => canonAdjAux cs 0 i.val j)

theorem ccan_eq_ccanB {d : ℕ} (cs : List Comp) (i j : Fin d) :
    ccan d cs i j = ccanB d cs i.val j.val := by
  unfold ccan ccanB canonAdj
  exact sum_fin_eq_sumAux (fun x => canonAdjAux cs 0 i.val x * canonAdjAux cs 0 x j.val)

theorem termCapCanon_eq_termCapB {d : ℕ} (cs : List Comp) (i j : Fin d) :
    termCapCanon d cs i j = termCapB d cs i.val j.val := by
  unfold termCapCanon termCapB canonAdj
  have hne : (i = j) ↔ (i.val = j.val) := Fin.ext_iff
  by_cases h : i = j
  · rw [if_pos h, if_pos (hne.mp h), dcanon_eq_dcanonB]
  · rw [if_neg h, if_neg (fun hv => h (hne.mpr hv))]
    by_cases hc : canonAdjAux cs 0 i.val j.val = 1
    · rw [if_pos hc, if_pos hc, ccan_eq_ccanB]
    · rw [if_neg hc, if_neg hc, dcanon_eq_dcanonB, dcanon_eq_dcanonB, ccan_eq_ccanB]

theorem termSatCanon_eq_termSatB {d : ℕ} (cs : List Comp) (m : Finset (Fin d)) (i j : Fin d) :
    termSatCanon d cs m i j = termSatB cs (bitsOf m) i.val j.val := by
  unfold termSatCanon termSatB canonAdj
  have hne : (i = j) ↔ (i.val = j.val) := Fin.ext_iff
  by_cases h : i = j
  · rw [if_pos h, if_pos (hne.mp h)]
    by_cases hi : i ∈ m
    · rw [if_pos hi, if_pos ((testBit_bitsOf_iff m i).mpr hi)]
    · rw [if_neg hi, if_neg (fun hb => hi ((testBit_bitsOf_iff m i).mp hb))]
  · rw [if_neg h, if_neg (fun hv => h (hne.mpr hv))]
    by_cases hc : canonAdjAux cs 0 i.val j.val = 1
    · rw [if_pos hc, if_pos hc]
      by_cases h1 : i ∈ m ∧ j ∈ m
      · rw [if_pos h1, if_pos]
        rw [Bool.and_eq_true]
        exact ⟨(testBit_bitsOf_iff m i).mpr h1.1, (testBit_bitsOf_iff m j).mpr h1.2⟩
      · rw [if_neg h1, if_neg]
        intro hb
        rw [Bool.and_eq_true] at hb
        exact h1 ⟨(testBit_bitsOf_iff m i).mp hb.1, (testBit_bitsOf_iff m j).mp hb.2⟩
    · rw [if_neg hc, if_neg hc]
      by_cases h1 : i ∉ m ∧ j ∉ m
      · rw [if_pos h1, if_pos]
        rw [Bool.and_eq_true]
        exact ⟨not_eq_true_of_false ((testBit_bitsOf_false_iff m i).mpr h1.1),
          not_eq_true_of_false ((testBit_bitsOf_false_iff m j).mpr h1.2)⟩
      · rw [if_neg h1, if_neg]
        intro hb
        rw [Bool.and_eq_true] at hb
        exact h1 ⟨(testBit_bitsOf_false_iff m i).mp (false_of_not_eq_true hb.1),
          (testBit_bitsOf_false_iff m j).mp (false_of_not_eq_true hb.2)⟩

theorem chargeCanon_eq_chargeB {d : ℕ} (cs : List Comp) (wtN : ℕ → ℕ → ℕ)
    (m : Finset (Fin d)) :
    chargeCanon d cs (fun i j => wtN i.val j.val) m = chargeB d cs wtN (bitsOf m) := by
  unfold chargeCanon chargeB
  have h1 : (∑ i : Fin d, ∑ j : Fin d,
      ((fun i j => wtN i.val j.val) i j : ℤ) * termSatCanon d cs m i j) =
      ∑ i : Fin d, ∑ j : Fin d,
        (wtN i.val j.val : ℤ) * termSatB cs (bitsOf m) i.val j.val := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [termSatCanon_eq_termSatB]
  have h2 : (∑ i : Fin d, ∑ j : Fin d,
      (wtN i.val j.val : ℤ) * termSatB cs (bitsOf m) i.val j.val) =
      ∑ i : Fin d, sumAux (fun j => (wtN i.val j : ℤ) * termSatB cs (bitsOf m) i.val j) d := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact sum_fin_eq_sumAux (fun j => (wtN i.val j : ℤ) * termSatB cs (bitsOf m) i.val j)
  rw [h1, h2]
  exact sum_fin_eq_sumAux (fun i => sumAux (fun j => (wtN i j : ℤ) * termSatB cs (bitsOf m) i j) d)

theorem budgetCanon_eq_budgetB {d : ℕ} (cs : List Comp) (wtN : ℕ → ℕ → ℕ) :
    budgetCanon d cs (fun i j => wtN i.val j.val) = budgetB d cs wtN := by
  unfold budgetCanon budgetB
  have h1 : (∑ i : Fin d, ∑ j : Fin d,
      ((fun i j => wtN i.val j.val) i j : ℤ) * termCapCanon d cs i j) =
      ∑ i : Fin d, ∑ j : Fin d, (wtN i.val j.val : ℤ) * termCapB d cs i.val j.val := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [termCapCanon_eq_termCapB]
  have h2 : (∑ i : Fin d, ∑ j : Fin d, (wtN i.val j.val : ℤ) * termCapB d cs i.val j.val) =
      ∑ i : Fin d, sumAux (fun j => (wtN i.val j : ℤ) * termCapB d cs i.val j) d := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact sum_fin_eq_sumAux (fun j => (wtN i.val j : ℤ) * termCapB d cs i.val j)
  rw [h1, h2]
  exact sum_fin_eq_sumAux (fun i => sumAux (fun j => (wtN i j : ℤ) * termCapB d cs i j) d)

theorem card_eq_popB {d : ℕ} (m : Finset (Fin d)) : m.card = popB d (bitsOf m) := by
  unfold popB
  rw [countAux_eq_sum_range, sum_range_eq_sum_fin d]
  have h1 : (∑ i : Fin d, if (bitsOf m).testBit i.val then (1 : ℕ) else 0) =
      ∑ i : Fin d, if i ∈ m then 1 else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [testBit_bitsOf_iff]
  rw [h1, Finset.sum_boole]
  have h2 : (Finset.univ.filter (fun i : Fin d => i ∈ m)) = m := by
    ext i
    simp
  rw [h2]
  simp

theorem blueCapB_eq {d : ℕ} (cs : List Comp) (m : Finset (Fin d)) (i : Fin d) :
    (((Finset.univ \ m).erase i).filter (fun j => canonAdj d cs i j = 0)).card =
      blueCapB d cs (bitsOf m) i.val := by
  rw [Finset.card_filter, sum_finset_eq_sum_fin]
  unfold blueCapB
  rw [countAux_eq_sum_range, sum_range_eq_sum_fin d]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hmem : j ∈ (Finset.univ \ m).erase i ↔ j.val ≠ i.val ∧ j ∉ m := by
    simp [Finset.mem_erase, Finset.mem_sdiff, Fin.ext_iff]
  have htb : (bitsOf m).testBit j.val = false ↔ j ∉ m := testBit_bitsOf_false_iff m j
  by_cases hL : j.val ≠ i.val ∧ j ∉ m
  · rw [if_pos (hmem.mpr hL)]
    by_cases h3 : canonAdjAux cs 0 i.val j.val = 0
    · have h3' : canonAdj d cs i j = 0 := h3
      have hR : j.val ≠ i.val ∧ (bitsOf m).testBit j.val = false ∧
          canonAdjAux cs 0 i.val j.val = 0 := ⟨hL.1, htb.mpr hL.2, h3⟩
      rw [if_pos h3', if_pos (decide_eq_true hR)]
    · have h3' : ¬canonAdj d cs i j = 0 := h3
      have hR : ¬(j.val ≠ i.val ∧ (bitsOf m).testBit j.val = false ∧
          canonAdjAux cs 0 i.val j.val = 0) := fun h => h3 h.2.2
      rw [if_neg h3', if_neg (fun h => hR (decide_eq_true_iff.mp h))]
  · rw [if_neg (fun h => hL (hmem.mp h))]
    have hR : ¬(j.val ≠ i.val ∧ (bitsOf m).testBit j.val = false ∧
        canonAdjAux cs 0 i.val j.val = 0) := fun h => hL ⟨h.1, htb.mp h.2.1⟩
    rw [if_neg (fun h => hR (decide_eq_true_iff.mp h))]

/-- **The reflected admissibility test is equivalent to `allowedCanon`.** -/
theorem allowedCanon_iff_maskB {d : ℕ} (cs : List Comp) (m : Finset (Fin d)) :
    allowedCanon d cs m ↔ allowedMaskB d cs (bitsOf m) = true := by
  unfold allowedCanon allowedMaskB
  rw [Bool.and_eq_true, Bool.and_eq_true]
  have hcard : m.card = popB d (bitsOf m) := card_eq_popB m
  have hcond1 : ((m.card : ℤ) + max 0 (14 - (d : ℤ)) ≤ (d : ℤ)) ↔
      decide ((popB d (bitsOf m) : ℤ) + max 0 (14 - (d : ℤ)) ≤ (d : ℤ)) = true := by
    rw [decide_eq_true_eq, hcard]
  have hcond2 : (∀ i ∈ Finset.univ \ m,
      (((Finset.univ \ m).erase i).filter (fun j => canonAdj d cs i j = 0)).card ≤ 9) ↔
      (List.range d).all (fun i => (bitsOf m).testBit i ||
        decide (blueCapB d cs (bitsOf m) i ≤ 9)) = true := by
    rw [List.all_eq_true]
    simp only [List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h i hi
      by_cases htb : (bitsOf m).testBit i = true
      · exact Or.inl htb
      · refine Or.inr ?_
        have hnotm : (⟨i, hi⟩ : Fin d) ∉ m :=
          (testBit_bitsOf_false_iff m ⟨i, hi⟩).mp (Bool.eq_false_iff.mpr htb)
        have hmem : (⟨i, hi⟩ : Fin d) ∈ Finset.univ \ m :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotm⟩
        rw [← blueCapB_eq cs m ⟨i, hi⟩]
        exact h ⟨i, hi⟩ hmem
    · intro h i hi
      obtain h1 | h2 := h i.val i.isLt
      · exact absurd ((testBit_bitsOf_iff m i).mp h1) (Finset.mem_sdiff.mp hi).2
      · rw [blueCapB_eq cs m i]
        exact h2
  have hcond3 : (∀ i j : Fin d, i ≠ j → termCapCanon d cs i j ≤ 0 →
      termSatCanon d cs m i j ≤ 0) ↔
      (List.range d).all (fun i =>
        (List.range d).all (fun j =>
          decide (i = j) || decide (¬(termCapB d cs i j ≤ 0)) ||
            decide (termSatB cs (bitsOf m) i j ≤ 0))) = true := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h i hi j hj
      by_cases hij : i = j
      · exact Or.inl (Or.inl hij)
      · by_cases hcap : termCapB d cs i j ≤ 0
        · refine Or.inr ?_
          have hcap' : termCapCanon d cs ⟨i, hi⟩ ⟨j, hj⟩ ≤ 0 := by
            rw [termCapCanon_eq_termCapB]
            exact hcap
          have hsat : termSatCanon d cs m ⟨i, hi⟩ ⟨j, hj⟩ ≤ 0 :=
            h ⟨i, hi⟩ ⟨j, hj⟩ (fun he => hij (congrArg Fin.val he)) hcap'
          rw [termSatCanon_eq_termSatB] at hsat
          exact hsat
        · exact Or.inl (Or.inr hcap)
    · intro h i j hij hcap
      obtain h1 | h2 := h i.val i.isLt j.val j.isLt
      · rcases h1 with h1 | h1
        · exact absurd h1 (fun h => hij (Fin.ext h))
        · rw [termCapCanon_eq_termCapB] at hcap
          exact absurd hcap h1
      · rw [termSatCanon_eq_termSatB]
        exact h2
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨hcond1.mp h1, hcond2.mp h2⟩, hcond3.mp h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨hcond1.mpr h1, hcond2.mpr h2, hcond3.mpr h3⟩

/-- **The reflection theorem.**  A statement over the bitmasks below `2 ^ d`,
phrased with `List.all` so that `decide` can check it, gives
`CanonicalSeparating d cs t`. -/
theorem canonicalSeparating_of_mask_reflection {d : ℕ} {cs : List Comp} {t : ℕ}
    (wtN : ℕ → ℕ → ℕ)
    (h : (List.range (2 ^ d)).all (fun x =>
      !allowedMaskB d cs x || decide (budgetB d cs wtN < (t : ℤ) * chargeB d cs wtN x)) = true) :
    CanonicalSeparating d cs t := by
  refine ⟨fun i j => wtN i.val j.val, fun m hall => ?_⟩
  have hx : bitsOf m ∈ List.range (2 ^ d) := List.mem_range.mpr (bitsOf_lt m)
  have h1 := (List.all_eq_true.mp h) (bitsOf m) hx
  have hallB : allowedMaskB d cs (bitsOf m) = true := (allowedCanon_iff_maskB cs m).mp hall
  rw [hallB] at h1
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · simp at h1
  · rw [decide_eq_true_eq] at h1
    rw [budgetCanon_eq_budgetB cs wtN, chargeCanon_eq_chargeB cs wtN m]
    exact h1

/-! ### Chunked enumeration of the masks

A single `decide` over all `2 ^ d` masks makes the kernel's reduction cache grow
without bound, so the enumeration is split into blocks of `step` masks.  Each
block is a separate `decide +kernel` call, and `checkList_range_of_chunks`
reassembles the blocks. -/

/-- The reflected statement on a list of bitmasks. -/
def checkList (d : ℕ) (cs : List Comp) (wtN : ℕ → ℕ → ℕ) (t : ℕ) (l : List ℕ) : Bool :=
  l.all (fun x =>
    !allowedMaskB d cs x || decide (budgetB d cs wtN < (t : ℤ) * chargeB d cs wtN x))

theorem checkList_append (d : ℕ) (cs : List Comp) (wtN : ℕ → ℕ → ℕ) (t : ℕ)
    (l₁ l₂ : List ℕ) :
    checkList d cs wtN t (l₁ ++ l₂) =
      (checkList d cs wtN t l₁ && checkList d cs wtN t l₂) := by
  simp [checkList, List.all_append]

/-- **The block combination lemma.**  If every block of `step` consecutive
bitmasks is checked, then so is the whole range of `step * n` bitmasks. -/
theorem checkList_range_of_chunks {d : ℕ} {cs : List Comp} {wtN : ℕ → ℕ → ℕ} {t step n : ℕ}
    (h : ∀ i < n, checkList d cs wtN t ((List.range step).map (step * i + ·)) = true) :
    checkList d cs wtN t (List.range (step * n)) = true := by
  induction n with
  | zero => simp [checkList]
  | succ n ih =>
    rw [Nat.mul_succ, List.range_add, checkList_append,
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    simp

/-- **The reflection theorem, block form.** -/
theorem canonicalSeparating_of_checkList {d : ℕ} {cs : List Comp} {t : ℕ}
    (wtN : ℕ → ℕ → ℕ)
    (h : checkList d cs wtN t (List.range (2 ^ d)) = true) :
    CanonicalSeparating d cs t := by
  refine ⟨fun i j => wtN i.val j.val, fun m hall => ?_⟩
  have hx : bitsOf m ∈ List.range (2 ^ d) := List.mem_range.mpr (bitsOf_lt m)
  have h1 := (List.all_eq_true.mp h) (bitsOf m) hx
  have hallB : allowedMaskB d cs (bitsOf m) = true := (allowedCanon_iff_maskB cs m).mp hall
  rw [hallB] at h1
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · simp at h1
  · rw [decide_eq_true_eq] at h1
    rw [budgetCanon_eq_budgetB cs wtN, chargeCanon_eq_chargeB cs wtN m]
    exact h1

end LeapsInBounds.Proofs.BookRamseyMaskReflection
