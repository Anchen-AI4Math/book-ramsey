module
public import LeapsInBounds.Proofs.BookRamseyDefectPathRows

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

variable (h : RealizedQuot p A a b)
include h

theorem leaf_cost (i : I) (hi : i ≠ c) : (∑ w ∈ col i, μ a b w) = 1 := by
  have hc := (show ∀ i : I, i ≠ c →
      (∑ w ∈ col i, cap w c) = 11 ∧ (∑ w ∈ col c, cap w i) = 10
      by decide +kernel) i hi
  have H : (∑ x ∈ col i, ∑ y ∈ col c, row b x y) =
      ∑ y ∈ col c, ∑ x ∈ col i, row b y x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => h.hA.symm _ _
  simp only [mixed h, ↓reduceIte, if_neg hi, sub_zero, Finset.sum_sub_distrib, hc.1, hc.2] at H
  omega

theorem centre_even : ∃ n : ℤ, (∑ w ∈ col c, μ a b w) = 2*n := by
  let f := fun x y : V => if x < y then row b x y else 0
  have Eq (x y : V) : row b x y = f x y + f y x := by
    rcases lt_trichotomy x y with he | he | he
    · simp [f, he, not_lt.mpr he.le]
    · subst y; simp [f,row,h.hA.loopless]
    · simp [f, he, not_lt.mpr he.le, row, h.hA.symm (b x).1 (b y).1]
  have H : (∑ x ∈ col c, ∑ y ∈ col c, row b x y) =
      2 * (∑ x ∈ col c, ∑ y ∈ col c, f x y) := by
    simp_rw [Eq, Finset.sum_add_distrib, two_mul]
    rw [Finset.sum_comm (f := fun x y => f y x)]
  simp only [mixed h, ↓reduceIte, Finset.sum_sub_distrib,
    show (∑ w ∈ col c, cap w c) = 8 by decide +kernel] at H
  exact ⟨4 - (∑ x ∈ col c, ∑ y ∈ col c, f x y), by omega⟩

theorem centre_sum : (∑ w, μ a b w) = 2 :=
  (rem_eq_mix_sum h c).symm.trans (by decide +kernel)

/-- The two units of mixed deficit mark one vertex each in a pair of
attachment classes.  The 6/0 case is precisely the one with μ(v)=1. -/
theorem positions :
    tally (μ a b) ∈ [[1,0,0,0,0,0,1], [0,0,1,0,1,0,0], [0,0,0,1,0,1,0]] := by
  obtain ⟨ht,hc,hl,hr,_⟩ := split (μ a b)
  obtain ⟨n,hn⟩ := centre_even h
  rw [centre_sum h] at ht
  rw [hn] at hc
  rw [leaf_cost h l (by decide)] at hl
  rw [leaf_cost h r (by decide)] at hr
  have H := ct_nonneg (μ a b) (fun w => deficit_nonnegative h.hA _ _)
  have h0 := H 0
  have h1 := H 1
  have h2 := H 2
  have h3 := H 3
  have h4 := H 4
  have h5 := H 5
  have h6 := H 6
  simp only [List.mem_cons, List.not_mem_nil, or_false, tally, List.cons.injEq, and_true]
  by_cases hv : ct (μ a b) 6 ≠ 0
  · left; omega
  right
  by_cases ht' : n = 0
  · left; omega
  right; omega

theorem unit (x : V) : μ a b x = 0 ∨ μ a b x = 1 := by
  have H := positions h
  simp only [List.mem_cons, List.not_mem_nil, or_false, tally, List.cons.injEq, and_true] at H
  have h0 : 0 ≤ μ a b x := deficit_nonnegative h.hA _ _
  have h1 : μ a b x ≤ ct (μ a b) (label x) :=
    Finset.single_le_sum (f := μ a b) (fun w _ => deficit_nonnegative h.hA _ _)
      (by simp [Refine.fibre])
  have he : ∀ w : V, label w = 0 ∨ label w = 1 ∨ label w = 2 ∨ label w = 3 ∨
      label w = 4 ∨ label w = 5 ∨ label w = 6 := by decide +kernel
  rcases he x with hx|hx|hx|hx|hx|hx|hx <;> rw [hx] at h1 <;> omega

#print axioms unit
#print axioms positions
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
