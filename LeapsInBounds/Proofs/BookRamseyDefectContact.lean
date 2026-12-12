module
public import LeapsInBounds.Proofs.BookRamseyDefectForcedPivot
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Forced
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

abbrev partner : Fin p.n := ⟨8,by decide⟩
def weight (i : Fin p.m) : ℤ := cutWeight 23 i
def wt (i : Fin p.m) : ℤ := cutWeight 22 i

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
  {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem prices :
    (∑ w, overlapFee (p.score weight 1 w) (p.score weight 1 w)) +
      (4 - ∑ i, p.incM pivot i * p.incM partner i) =
      p.gain weight 1 pivot + p.gain weight 1 partner + 1 ∧
    (∀ i : Fin p.m, 0 ≤ weight i ∧ (1 ≤ weight i ∨ p.rem i.val = 0)) ∧
    (∀ i : Fin p.m, 0 ≤ wt i) ∧
    (∀ w, w ≠ pivot → w ≠ partner → (∑ i, wt i * p.incM w i) ≤ 1) ∧
    1 * p.rho pivot < (∑ i, wt i * p.baseTheta pivot i) := by decide +kernel

variable (h : RealizedQuot p A a b)
include h

theorem mixed (v : Fin p.n) (i : Fin p.m) :
    deficit 2 9 A (a i).1 (b v).1 =
    (p.hiCap (p.M.getD v.val 0) i.val : ℤ) -
      ∑ j : Fin (rootCells p).length, if (rootLabel p j).testBit i.val then
        ((highCounts (qm := p) b (rootCells p) v).getD j.val 0 : ℤ) else 0 := by
  rw [mix_eq_hiCap_sub h, counts_sum h h.partition v
    (fun w => (p.M.getD w.val 0).testBit i.val)
    (fun c => (rootLabel p c).testBit i.val)
    (fun c w hc => by rw [(rootCells_hit p c w).mp hc])]

theorem pivot_zero (i : Fin p.m) : deficit 2 9 A (a i).1 (b pivot).1 = 0 := by
  rw [mixed h,counts h]
  revert i
  decide +kernel

theorem contact :
    deficit 2 9 A (b pivot).1 (b partner).1 = 1 ∧
    ∀ i, deficit 2 9 A (a i).1 (b partner).1 = 0 := by
  obtain ⟨hw,hr,ht,hb,hlt⟩ := prices
  have H := h.overlap_cut weight weight 1 1 pivot partner (by decide)
  rw [hw] at H
  simp only [pivot_zero h, mul_zero, Finset.sum_const_zero] at H
  have nn (i : Fin p.m) : 0 ≤ weight i * deficit 2 9 A (a i).1 (b partner).1 :=
    mul_nonneg (hr i).1 (deficit_nonnegative h.hA _ _)
  have ny := Finset.sum_nonneg (s := Finset.univ) fun i _ => nn i
  have nz := deficit_nonnegative h.hA (b pivot).1 (b partner).1
  have ne : deficit 2 9 A (b pivot).1 (b partner).1 ≠ 0 :=
    fun hz => not_lt_of_ge (h.tight_cut pivot partner wt 1 (pivot_zero h) hz ht hb) hlt
  refine ⟨by omega, fun i => ?_⟩
  rcases (hr i).2 with hi|hi
  · have le := Finset.single_le_sum (f := fun j => weight j * deficit 2 9 A (a j).1 (b partner).1)
      (fun j _ => nn j) (Finset.mem_univ i)
    have n := deficit_nonnegative h.hA (a i).1 (b partner).1
    have lh := mul_le_mul_of_nonneg_right hi n
    rw [one_mul] at lh
    omega
  · have he := rem_eq_mix_sum h i
    rw [hi,Nat.cast_zero] at he
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => deficit_nonnegative h.hA _ _)).mp
      he.symm partner (Finset.mem_univ partner)

#print axioms contact
end Five.Forced
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
