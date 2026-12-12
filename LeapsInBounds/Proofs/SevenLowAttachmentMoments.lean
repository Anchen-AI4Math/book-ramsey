module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic

@[expose] public section

/-!
# Recovering attachment multiplicities from first and second moments

For attachments of size one, two or three with exactly two triples (which
may coincide), the two triples and the singleton/pair containment moments
determine the multiplicity of every possible attachment. This is the
mathematical completeness step behind the residual-equation enumeration.
It is independent of any particular archive, graph, or SAT solver.
-/

namespace LeapsInBounds.Proofs.SevenLowAttachmentMoments

open scoped BigOperators

abbrev Label := Finset (Fin 7)

/-- Sum of the multiplicities of labels containing s. -/
def moment (n : Label → ℤ) (s : Label) : ℤ :=
  ∑ t : Label, if s ⊆ t then n t else 0

def tripleMass (x y t : Label) : ℤ :=
  (if t = x then 1 else 0) + (if t = y then 1 else 0)

def tripleMoment (x y s : Label) : ℤ :=
  (if s ⊆ x then 1 else 0) + (if s ⊆ y then 1 else 0)

def pairPrediction (b : Label → ℤ) (x y s : Label) : ℤ :=
  b s - tripleMoment x y s

def singlePrediction (b : Label → ℤ) (x y s : Label) : ℤ :=
  b s - tripleMoment x y s -
    ∑ t : Label, if t.card = 2 ∧ s ⊆ t then pairPrediction b x y t else 0

/-- Predicted multiplicities are signed; a negative entry excludes a candidate. -/
def prediction (b : Label → ℤ) (x y s : Label) : ℤ :=
  if s.card = 3 then tripleMass x y s
  else if s.card = 2 then pairPrediction b x y s
  else if s.card = 1 then singlePrediction b x y s
  else 0

private theorem card_lt_of_subset_ne {s t : Label} (hsub : s ⊆ t) (hne : t ≠ s) :
    s.card < t.card := by
  by_contra! h
  exact hne (Finset.eq_of_subset_of_card_le hsub h).symm

theorem moment_split (n : Label → ℤ) (s : Label) :
    moment n s = n s + ∑ t : Label, if s ⊆ t ∧ t ≠ s then n t else 0 := by
  unfold moment
  have he : (∑ t : Label, if s ⊆ t then n t else 0) =
      ∑ t : Label, ((if t = s then n t else 0) +
        (if s ⊆ t ∧ t ≠ s then n t else 0)) := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : t = s
    · subst t
      simp
    · by_cases hs : s ⊆ t <;> simp [h, hs]
  rw [he, Finset.sum_add_distrib]
  simp

theorem sum_triple_mass (x y s : Label) :
    (∑ t : Label, if s ⊆ t then tripleMass x y t else 0) =
      tripleMoment x y s := by
  unfold tripleMoment
  have he : (∑ t : Label, if s ⊆ t then tripleMass x y t else 0) =
      ∑ t : Label, ((if t = x then (if s ⊆ x then (1 : ℤ) else 0) else 0) +
        (if t = y then (if s ⊆ y then (1 : ℤ) else 0) else 0)) := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases hx : t = x
    · subst t
      by_cases hy : x = y
      · subst y
        by_cases hs : s ⊆ x <;> simp [tripleMass, hs]
      · by_cases hs : s ⊆ x <;> simp [tripleMass, hy, hs]
    · by_cases hy : t = y
      · subst t
        by_cases hs : s ⊆ y <;> simp [tripleMass, hx, hs]
      · simp [tripleMass, hx, hy]
  rw [he, Finset.sum_add_distrib]
  simp

theorem triple_mass_zero {x y t : Label}
    (hx : x.card = 3) (hy : y.card = 3) (ht : t.card ≠ 3) :
    tripleMass x y t = 0 := by
  have htx : t ≠ x := fun he => ht (by simpa [he] using hx)
  have hty : t ≠ y := fun he => ht (by simpa [he] using hy)
  simp [tripleMass, htx, hty]

/-- The pair residual equation, with multiplicity of coincident triples. -/
theorem pair_eq_prediction (n b : Label → ℤ) (x y : Label)
    (hx : x.card = 3) (hy : y.card = 3)
    (support : ∀ t, t.card = 0 ∨ 3 < t.card → n t = 0)
    (triples : ∀ t, t.card = 3 → n t = tripleMass x y t)
    (moments : ∀ s, s.card = 1 ∨ s.card = 2 → moment n s = b s)
    (s : Label) (hs : s.card = 2) :
    n s = pairPrediction b x y s := by
  have he : (∑ t : Label, if s ⊆ t ∧ t ≠ s then n t else 0) =
      ∑ t : Label, if s ⊆ t then tripleMass x y t else 0 := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases hsub : s ⊆ t
    · by_cases hne : t = s
      · subst t
        have hn3 : s.card ≠ 3 := by omega
        simp [triple_mass_zero hx hy hn3]
      · have hlt := card_lt_of_subset_ne hsub hne
        by_cases ht : t.card = 3
        · simp [hsub, hne, triples t ht]
        · have hgt : 3 < t.card := by omega
          simp [hsub, hne, support t (Or.inr hgt), triple_mass_zero hx hy ht]
    · simp [hsub]
  have hm := moments s (Or.inr hs)
  rw [moment_split, he, sum_triple_mass] at hm
  unfold pairPrediction
  omega

/-- The singleton residual equation once the pair residuals are known. -/
theorem single_eq_prediction (n b : Label → ℤ) (x y : Label)
    (hx : x.card = 3) (hy : y.card = 3)
    (support : ∀ t, t.card = 0 ∨ 3 < t.card → n t = 0)
    (triples : ∀ t, t.card = 3 → n t = tripleMass x y t)
    (moments : ∀ s, s.card = 1 ∨ s.card = 2 → moment n s = b s)
    (s : Label) (hs : s.card = 1) :
    n s = singlePrediction b x y s := by
  have hp := pair_eq_prediction n b x y hx hy support triples moments
  have he : (∑ t : Label, if s ⊆ t ∧ t ≠ s then n t else 0) =
      ∑ t : Label, ((if t.card = 2 ∧ s ⊆ t then pairPrediction b x y t else 0) +
        (if s ⊆ t then tripleMass x y t else 0)) := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases hsub : s ⊆ t
    · by_cases hne : t = s
      · subst t
        have hn3 : s.card ≠ 3 := by omega
        simp [hs, triple_mass_zero hx hy hn3]
      · have hlt := card_lt_of_subset_ne hsub hne
        by_cases ht2 : t.card = 2
        · have hn3 : t.card ≠ 3 := by omega
          simp [hsub, hne, ht2, hp t ht2, triple_mass_zero hx hy hn3]
        · by_cases ht3 : t.card = 3
          · simp [hsub, hne, ht2, triples t ht3]
          · have hgt : 3 < t.card := by omega
            simp [hsub, hne, ht2, support t (Or.inr hgt), triple_mass_zero hx hy ht3]
    · simp [hsub]
  have hm := moments s (Or.inl hs)
  rw [moment_split, he, Finset.sum_add_distrib, sum_triple_mass] at hm
  unfold singlePrediction
  omega

/-- Completeness of the residual calculation: every actual multiplicity
is the predicted one, not just every syntactically listed design. -/
theorem counts_eq_prediction (n b : Label → ℤ) (x y : Label)
    (hx : x.card = 3) (hy : y.card = 3)
    (support : ∀ t, t.card = 0 ∨ 3 < t.card → n t = 0)
    (triples : ∀ t, t.card = 3 → n t = tripleMass x y t)
    (moments : ∀ s, s.card = 1 ∨ s.card = 2 → moment n s = b s) :
    ∀ s, n s = prediction b x y s := by
  intro s
  unfold prediction
  by_cases h3 : s.card = 3
  · rw [if_pos h3]
    exact triples s h3
  · rw [if_neg h3]
    by_cases h2 : s.card = 2
    · rw [if_pos h2]
      exact pair_eq_prediction n b x y hx hy support triples moments s h2
    · rw [if_neg h2]
      by_cases h1 : s.card = 1
      · rw [if_pos h1]
        exact single_eq_prediction n b x y hx hy support triples moments s h1
      · rw [if_neg h1]
        exact support s (by omega)

/-- Integer multiplicity of a label on a finite outside set. -/
def fiberCount {α : Type*} (H : Finset α) (f : α → Label) (t : Label) : ℤ :=
  ∑ z ∈ H, if f z = t then 1 else 0

theorem fiberCount_nonneg {α : Type*} (H : Finset α) (f : α → Label) (t : Label) :
    0 ≤ fiberCount H f t := by
  unfold fiberCount
  apply Finset.sum_nonneg
  intro z _
  split <;> omega

theorem fiberCount_card {α : Type*} (H : Finset α) (f : α → Label) (t : Label) :
    fiberCount H f t = ((H.filter (fun z => f z = t)).card : ℤ) := by
  unfold fiberCount
  rw [← Finset.sum_filter]
  simp

/-- Double counting: a containment moment counts exactly the outside
vertices adjacent to every low vertex in s. -/
theorem moment_fiberCount {α : Type*} (H : Finset α) (f : α → Label) (s : Label) :
    moment (fiberCount H f) s =
      ∑ z ∈ H, if s ⊆ f z then (1 : ℤ) else 0 := by
  classical
  unfold moment fiberCount
  have he : (∑ t : Label, if s ⊆ t then ∑ z ∈ H, (if f z = t then (1 : ℤ) else 0) else 0) =
      ∑ t : Label, ∑ z ∈ H, (if s ⊆ t ∧ f z = t then (1 : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : s ⊆ t <;> simp [ht]
  rw [he, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have hsum : (∑ t : Label, if s ⊆ t ∧ f z = t then (1 : ℤ) else 0) =
      ∑ t : Label, if t = f z then (if s ⊆ f z then (1 : ℤ) else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = f z
    · subst t
      simp
    · have ht' : f z ≠ t := Ne.symm ht
      simp [ht, ht']
  rw [hsum]
  simp

end LeapsInBounds.Proofs.SevenLowAttachmentMoments
