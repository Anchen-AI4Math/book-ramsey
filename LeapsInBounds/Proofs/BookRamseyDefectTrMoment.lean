module
public import LeapsInBounds.Proofs.BookRamseyDefectTrLayout
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


def spike {α : Type} [DecidableEq α] (i j : α) : ℤ := if i = j then 1 else 0
def flagP (i : V) : ℤ := if i ∈ P then 1 else 0
def closed (r : Mat) (i j : V) := r i j + spike i j
def momentCap (l m q : ℤ) :=
  4*l*l + 6*l - m - m*m - (2*q+1)*(10*l-2*m) + 22*(q*(q+1))

variable {r d : Mat}

theorem flagMass : ∀ i ∈ E ∪ P, mass i = 2*flagP i := by decide +kernel
theorem flagCommon : ∀ i ∈ E ∪ P, ∀ j ∈ E ∪ P, i ≠ j →
    common i j = flagP i * flagP j := by decide +kernel

namespace Frame
variable (h : Frame r d)
include h

theorem sum_closed (i) : (∑ z, closed r i z) = 10-mass i := by
  simp [closed,spike,Finset.sum_add_distrib,h.deg]
  omega

theorem dot_closed (i j) :
    (∑ z, closed r i z * closed r j z) = dot r i j + 2*r i j + spike i j := by
  simp only [closed,add_mul,mul_add,spike,Finset.sum_add_distrib,ite_mul,mul_ite]
  simp [dot,h.sym j i,eq_comm (a := j) (b := i)]
  <;> omega

theorem pair_closed {i j} (hi : i ∈ E ∪ P) (hj : j ∈ E ∪ P) :
    (∑ z, closed r i z * closed r j z) ≤
      4 + spike i j * (6-flagP i) - flagP i * flagP j := by
  rw [h.dot_closed]
  by_cases he : i = j
  · subst j
    have hc : dot r i i = 9 - mass i := by
      rw [← h.deg]
      refine Finset.sum_congr rfl fun z _ => ?_
      rcases h.bit i z with hs|hs <;> rw [hs] <;> decide
    rw [hc,h.loop,flagMass i hi,spike,if_pos rfl]
    unfold flagP
    split <;> decide
  have hp := h.pair i j he
  rw [flagCommon i hi j hj he] at hp
  rw [spike,if_neg he]
  have := h.nn i j
  omega

theorem closed_moment (U : Finset V) (hu : U ⊆ E ∪ P) (q : ℤ) :
    (∑ z ∈ E, residual q (∑ x ∈ U, closed r x z)) +
      (∑ z ∈ P, residual q (∑ x ∈ U, closed r x z)) ≤
      momentCap (card U) (∑ i ∈ U, flagP i) q := by
  let f (z) := ∑ x ∈ U, closed r x z
  have sq : (∑ z, f z * f z) ≤
      4*card U*card U + 6*card U - (∑ i ∈ U, flagP i) -
        (∑ i ∈ U, flagP i)*(∑ i ∈ U, flagP i) := by
    have hupp := Finset.sum_le_sum (s := U) (fun i hi =>
      Finset.sum_le_sum (s := U) (fun j hj => h.pair_closed (hu hi) (hu hj)))
    have hd (i) (hi : i ∈ U) : (∑ j ∈ U, spike i j * (6-flagP i)) = 6-flagP i := by
      simp [spike,ite_mul,hi]
    have he : (∑ z, f z * f z) = ∑ i ∈ U, ∑ j ∈ U, ∑ z, closed r i z * closed r j z := by
      unfold f
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [he]
    refine hupp.trans (le_of_eq ?_)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [Finset.sum_congr rfl hd]
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,card]
    ring
  have deg : (∑ z, f z) = 10 * card U - 2 * ∑ i ∈ U, flagP i := by
    unfold f
    rw [Finset.sum_comm]
    simp_rw [h.sum_closed]
    rw [Finset.sum_sub_distrib,Finset.sum_congr rfl (fun i hi => flagMass i (hu hi))]
    simp [card,Finset.mul_sum,mul_comm]
  rw [← Finset.sum_union ep]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (E ∪ P))
    (fun _ _ _ => residual_nn _ _)) ?_
  have expand (t) : residual q t = t*t - (2*q+1)*t + q*(q+1) := by
    unfold residual
    ring
  change (∑ z, residual q (f z)) ≤ _
  simp only [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,deg,momentCap]
  exact add_le_add (sub_le_sub sq le_rfl) (le_of_eq (by rw [show (p.n : ℤ) = 22 by decide +kernel]; ring))

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
