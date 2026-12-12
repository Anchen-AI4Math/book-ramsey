module
public import LeapsInBounds.Proofs.BookRamseyDefectReflect
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


open LeapsInBounds.Proofs.DoubleProjection

variable {r d : Mat}
variable {A : Fin 25 → Fin 25 → ℤ}
    {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
    {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}


def graph (A : Fin 25 → Fin 25 → ℤ)
    (b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) : Mat :=
  fun x y => A (b x).1 (b y).1

theorem realMoment (hr : RealizedQuot p A a b) (s : ℕ → V)
    (hinj : Set.InjOn s (↑(Finset.range 14) : Set ℕ))
    (deg : ∀ i, 2 ≤ i → i < 14 → p.highDegree (s i) = (degree i : ℤ))
    (U : Finset ℕ) (hu : ∀ i ∈ U, 2 ≤ i ∧ i < 14) :
    2*(∑ i ∈ U, (degree i : ℤ)) + 2*(∑ i ∈ U, ∑ j ∈ U, graph A b (s i) (s j)) +
      (∑ z ∈ Finset.range 14, residual 1 (∑ i ∈ U, graph A b (s i) (s z))) ≤
      4*(U.card : ℤ)*(U.card-1 : ℕ) + 44 := by
  let R := graph A b
  have hs : Set.InjOn s (↑U : Set ℕ) :=
    hinj.mono fun i hi => Finset.mem_range.mpr (hu i hi).2
  have hc (i) (hi : i ∈ U) (j) (hj : j ∈ U) :
      p.budget R (s i) (s j) ≤
        4 - 2*R (s i) (s j) + (if i = j then (degree i : ℤ) - 4 else 0) := by
    by_cases he : i = j
    · subst j
      have hl : R (s i) (s i) = 0 := hr.hA.loopless _
      rw [QModel.budget,if_pos rfl,if_pos rfl,deg i (hu i hi).1 (hu i hi).2,hl]
      omega
    have hn : s i ≠ s j := fun h' => he (hs hi hj h')
    rw [QModel.budget,if_neg hn,if_neg he,QModel.pairCap]
    omega
  have hrow (i) (hi : i ∈ U) : (∑ j ∈ U, p.budget R (s i) (s j)) ≤
      (U.card : ℤ) * 4 - 2*(∑ j ∈ U, R (s i) (s j)) + ((degree i : ℤ) - 4) := by
    have H := Finset.sum_le_sum (s := U) (hc i hi)
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
        ← Finset.mul_sum,Finset.sum_ite_eq,if_pos hi] at H
    exact H
  have hp := Finset.sum_le_sum (s := U) hrow
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum] at hp
  have H := hr.multirow 1 (U.image s) ((Finset.range 14).image s)
  change (∑ z ∈ (Finset.range 14).image s, residual 1 (∑ x ∈ U.image s, R x z)) ≤
    (∑ x ∈ U.image s, ∑ y ∈ U.image s, p.budget R x y) -
      (2*1+1)*(∑ x ∈ U.image s, p.highDegree x) + p.n * ((1 : ℤ)*(1+1)) at H
  rw [Finset.sum_image hinj] at H
  simp_rw [Finset.sum_image hs] at H
  have hd : (∑ i ∈ U, p.highDegree (s i)) = (∑ i ∈ U, (degree i : ℤ)) :=
    Finset.sum_congr rfl fun i hi => deg i (hu i hi).1 (hu i hi).2
  have hn : p.n = 22 := by decide +kernel
  rw [hd,hn] at H
  have hs' : 4*(U.card : ℤ)*(U.card-1 : ℕ) =
      (U.card : ℤ) * (U.card * 4) - (U.card : ℤ) * 4 := by
    by_cases hz : U.card = 0
    · simp [hz]
    rw [Nat.cast_sub (show 1 ≤ U.card by omega),Nat.cast_one]
    ring
  rw [hs']
  change 2*(∑ i ∈ U, (degree i : ℤ)) + 2*(∑ i ∈ U, ∑ j ∈ U, R (s i) (s j)) +
      (∑ z ∈ Finset.range 14, residual 1 (∑ i ∈ U, R (s i) (s z))) ≤ _
  omega

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles
