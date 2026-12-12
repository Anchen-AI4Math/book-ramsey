module
public import LeapsInBounds.Proofs.BookRamseyDefectDualConfig
public import LeapsInBounds.Proofs.WeightedEdgeCover
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Dual
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096


open WeightedEdgeCover


variable {r : Layout}
variable {A : Fin 25 → Fin 25 → ℤ}
  {a : Fin 5 ≃ {u // u ∈ lowVertices A}}
  {b : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def R (b : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A}) (i j : V) :=
  A (b i).1 (b j).1

variable (h : RealizedQuot r.d.model A a b)
include h

theorem total (i : V) : (∑ z, R b i z) = 9 - (bitCountN 5 (r.d.model.M.getD i.val 0) : ℤ) := by
  have hd := high_deg_eq_9 h.hdeg b i
  obtain ⟨hl,hc⟩ := low_high_disjoint_cover A
  unfold deg at hd
  have hs := Finset.sum_union hl (f := A (b i).1)
  rw [hc] at hs
  erw [hs, mv_deg_eq h i, sum_over_H b] at hd
  change (bitCountN 5 (r.d.model.M.getD i.val 0) : ℤ) + (∑ z : V, R b i z) = 9 at hd
  omega

theorem pair (i j : V) (hne : i ≠ j) :
    (∑ z, R b i z * R b j z) ≤
    4 - 2 * R b i j - (bitCountN 5 (r.d.model.M.getD i.val 0 &&& r.d.model.M.getD j.val 0) : ℤ) := by
  obtain ⟨hd,hc⟩ := low_high_disjoint_cover A
  have hl : (∑ z ∈ lowVertices A, A z (b i).1 * A z (b j).1) =
      (bitCountN 5 (r.d.model.M.getD i.val 0 &&& r.d.model.M.getD j.val 0) : ℤ) := by
    rw [sum_over_L a, bitCountN_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [h.hM_spec k i, h.hM_spec k j, Nat.testBit_and]
    cases (r.d.model.M.getD i.val 0).testBit k.val <;>
      cases (r.d.model.M.getD j.val 0).testBit k.val <;> simp
  have H := high_pair_deficit_formula h.hA hd hc
    (fun he => hne (b.injective (Subtype.ext he))) (high_deg_eq_9 h.hdeg b i)
    (high_deg_eq_9 h.hdeg b j)
  rw [hl, sum_over_H b] at H
  have hn := deficit_nonnegative h.hA (b i).1 (b j).1
  change deficit 2 9 A (b i).1 (b j).1 =
    4 - 2 * R b i j - (bitCountN 5 (r.d.model.M.getD i.val 0 &&& r.d.model.M.getD j.val 0) : ℤ) -
      (∑ z : V, R b i z * R b j z) at H
  omega

variable {X Y : ℕ} (hT : ∀ i : V, R b (pivot r) i = valZ (X.testBit i.val))
  (hB : ∀ i : V, R b (partner r) i = valZ (Y.testBit i.val))
include hT hB

theorem endpoint (i : I) :
    R b (ext r i) (pivot r) = valZ (tx r X i.val) ∧ R b (ext r i) (partner r) = valZ (bx r Y i.val) :=
  ⟨(h.hA.symm _ _).trans (hT (ext r i)), (h.hA.symm _ _).trans (hB (ext r i))⟩

theorem rowdeg (i : I) :
    (∑ j : I, R b (ext r i) (ext r j)) =
      9 - (bitCountN 5 (mask r i.val) : ℤ) - valZ (tx r X i.val) - valZ (bx r Y i.val) := by
  have t := total h (ext r i)
  obtain ⟨ht,hb⟩ := endpoint h hT hB i
  rw [split20 r,ht,hb] at t
  change _ = 9 - (bitCountN 5 (mask r i.val) : ℤ) at t
  omega

theorem rowpair (i j : I) (hne : i ≠ j) :
    (∑ z : I, R b (ext r i) (ext r z) * R b (ext r j) (ext r z)) ≤
    4 - 2 * R b (ext r i) (ext r j) - (bitCountN 5 (mask r i.val &&& mask r j.val) : ℤ) -
      valZ (tx r X i.val) * valZ (tx r X j.val) - valZ (bx r Y i.val) * valZ (bx r Y j.val) := by
  have t := pair h (ext r i) (ext r j) (fun he => hne ((ext_spec r).2 i j he))
  obtain ⟨ht,hb⟩ := endpoint h hT hB i
  obtain ⟨ht',hb'⟩ := endpoint h hT hB j
  rw [split20 r,ht,hb,ht',hb'] at t
  change _ ≤ 4 - 2 * _ - (bitCountN 5 (mask r i.val &&& mask r j.val) : ℤ) at t
  omega


theorem mixedExt (hs : fields r X Y) (i : I) (j : Fin 7) :
    (∑ z : I, R b (ext r i) (ext r z) * valZ ((full r X Y z.val).testBit j.val)) ≤
      cap r X Y i.val j.val := by
  by_cases hj : j.val < 5
  · let l : Fin 5 := ⟨j.val,hj⟩
    have t := (mixed_count_bounds h l (ext r i)).2
    change (∑ z : V, if (r.d.M.getD z.val 0).testBit j.val then R b (ext r i) z else 0) ≤
      (r.d.model.hiCap (mask r i.val) j.val : ℤ) at t
    rw [split20 r,(endpoint h hT hB i).1,(endpoint h hT hB i).2] at t
    have eq (z : I) : (full r X Y z.val).testBit j.val =
        (r.d.M.getD (ext r z).val 0).testBit j.val := (hs z).2.2.1 l
    simp_rw [eq]
    simp only [cap]
    rw [if_pos hj]
    simp only [valZ,mul_ite,mul_one,mul_zero]
    unfold valZ at t
    omega
  obtain hj'|hj' : j.val = 5 ∨ j.val = 6 := by omega
  · have t := pair h (ext r i) (pivot r) ((ext_spec r).1 i).1
    have hx : R b (pivot r) (pivot r) = 0 := h.hA.loopless _
    rw [split20 r,(endpoint h hT hB i).1, hx] at t
    have eq (z : I) : valZ ((full r X Y z.val).testBit 5) = R b (pivot r) (ext r z) := by
      rw [(hs z).2.2.2.1,hT];rfl
    simp_rw [hj',eq]
    rw [mul_zero,add_zero, (endpoint h hT hB i).2,hT] at t
    exact le_sub_iff_add_le.mpr t
  · have t := pair h (ext r i) (partner r) ((ext_spec r).1 i).2
    have hbb : R b (partner r) (partner r) = 0 := h.hA.loopless _
    rw [split20 r,(endpoint h hT hB i).2, hbb] at t
    have eq (z : I) : valZ ((full r X Y z.val).testBit 6) = R b (partner r) (ext r z) := by
      rw [(hs z).2.2.2.2,hB];rfl
    simp_rw [hj',eq]
    rw [mul_zero,add_zero,(endpoint h hT hB i).1,hB] at t
    exact le_sub_iff_add_le.mpr t

end Five.Dual
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
