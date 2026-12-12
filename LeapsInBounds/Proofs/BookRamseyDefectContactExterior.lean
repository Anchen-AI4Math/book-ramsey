module
public import LeapsInBounds.Proofs.BookRamseyDefectContactCfg
public import LeapsInBounds.Proofs.WeightedEdgeCover
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Forced
set_option maxHeartbeats 50000000
set_option maxRecDepth 16384


open WeightedEdgeCover


theorem split20 (f : V → ℤ) :
    (∑ z, f z) = (∑ j : I, f (ext j)) + f pivot + f partner := by
  rw [Fin.sum_univ_def,Fin.sum_univ_def]
  change f ⟨0,by decide⟩ + (f ⟨1,by decide⟩ + (f ⟨2,by decide⟩ + (f ⟨3,by decide⟩ + (f ⟨4,by decide⟩ + (f ⟨5,by decide⟩ + (f ⟨6,by decide⟩ + (f ⟨7,by decide⟩ + (f ⟨8,by decide⟩ + (f ⟨9,by decide⟩ + (f ⟨10,by decide⟩ + (f ⟨11,by decide⟩ + (f ⟨12,by decide⟩ + (f ⟨13,by decide⟩ + (f ⟨14,by decide⟩ + (f ⟨15,by decide⟩ + (f ⟨16,by decide⟩ + (f ⟨17,by decide⟩ + (f ⟨18,by decide⟩ + (f ⟨19,by decide⟩ + (0)))))))))))))))))))) = (f ⟨0,by decide⟩ + (f ⟨1,by decide⟩ + (f ⟨2,by decide⟩ + (f ⟨3,by decide⟩ + (f ⟨4,by decide⟩ + (f ⟨5,by decide⟩ + (f ⟨6,by decide⟩ + (f ⟨7,by decide⟩ + (f ⟨19,by decide⟩ + (f ⟨9,by decide⟩ + (f ⟨10,by decide⟩ + (f ⟨11,by decide⟩ + (f ⟨12,by decide⟩ + (f ⟨13,by decide⟩ + (f ⟨14,by decide⟩ + (f ⟨15,by decide⟩ + (f ⟨16,by decide⟩ + (f ⟨17,by decide⟩ + (0))))))))))))))))))) + f pivot + f partner
  change _ = _ + f ⟨18,by decide⟩ + f ⟨8,by decide⟩
  abel

theorem ext_spec :
    (∀ i : I, ext i ≠ pivot ∧ ext i ≠ partner) ∧
    (∀ i j : I, ext i = ext j → i = j) := by decide +kernel

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
  {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def R (b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) (i j : V) :=
  A (b i).1 (b j).1

variable (h : RealizedQuot p A a b)
include h

theorem total (i : V) : (∑ z, R b i z) = 9 - (bitCountN p.m (p.M.getD i.val 0) : ℤ) := by
  have hd := high_deg_eq_9 h.hdeg b i
  obtain ⟨hl,hc⟩ := low_high_disjoint_cover A
  unfold deg at hd
  have hs := Finset.sum_union hl (f := A (b i).1)
  rw [hc] at hs
  rw [hs, mv_deg_eq h i, sum_over_H b] at hd
  change (bitCountN p.m (p.M.getD i.val 0) : ℤ) + (∑ z : V, R b i z) = 9 at hd
  omega

theorem pair (i j : V) (hne : i ≠ j) :
    (∑ z, R b i z * R b j z) ≤
    4 - 2 * R b i j - (bitCountN 5 (p.M.getD i.val 0 &&& p.M.getD j.val 0) : ℤ) := by
  obtain ⟨hd,hc⟩ := low_high_disjoint_cover A
  have hl : (∑ z ∈ lowVertices A, A z (b i).1 * A z (b j).1) =
      (bitCountN p.m (p.M.getD i.val 0 &&& p.M.getD j.val 0) : ℤ) := by
    rw [sum_over_L a, bitCountN_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h.hM_spec k i, h.hM_spec k j, Nat.testBit_and]
    cases (p.M.getD i.val 0).testBit k.val <;>
      cases (p.M.getD j.val 0).testBit k.val <;> simp
  have H := high_pair_deficit_formula h.hA hd hc
    (fun he => hne (b.injective (Subtype.ext he))) (high_deg_eq_9 h.hdeg b i)
    (high_deg_eq_9 h.hdeg b j)
  rw [hl, sum_over_H b] at H
  have hn := deficit_nonnegative h.hA (b i).1 (b j).1
  change deficit 2 9 A (b i).1 (b j).1 =
    4 - 2 * R b i j - (bitCountN 5 (p.M.getD i.val 0 &&& p.M.getD j.val 0) : ℤ) -
      (∑ z : V, R b i z * R b j z) at H
  omega

variable {s : ℕ} (hT : ∀ i : V, R b pivot i = valZ ((17987 : ℕ).testBit i.val))
  (hB : ∀ i : V, R b partner i = valZ (s.testBit i.val))
include hT hB

theorem endpoint (i : I) :
    R b (ext i) pivot = valZ (tx i.val) ∧ R b (ext i) partner = valZ (bx s i.val) :=
  ⟨(h.hA.symm _ _).trans (hT (ext i)), (h.hA.symm _ _).trans (hB (ext i))⟩

theorem rowdeg (i : I) :
    (∑ j : I, R b (ext i) (ext j)) =
      9 - (bitCountN 5 (mask i.val) : ℤ) - valZ (tx i.val) - valZ (bx s i.val) := by
  have t := total h (ext i)
  obtain ⟨ht,hb⟩ := endpoint h hT hB i
  rw [split20,ht,hb] at t
  change _ = 9 - (bitCountN 5 (mask i.val) : ℤ) at t
  omega

theorem rowpair (i j : I) (hne : i ≠ j) :
    (∑ z : I, R b (ext i) (ext z) * R b (ext j) (ext z)) ≤
    4 - 2 * R b (ext i) (ext j) - (bitCountN 5 (mask i.val &&& mask j.val) : ℤ) -
      valZ (tx i.val) * valZ (tx j.val) - valZ (bx s i.val) * valZ (bx s j.val) := by
  have t := pair h (ext i) (ext j) (fun he => hne (ext_spec.2 i j he))
  obtain ⟨ht,hb⟩ := endpoint h hT hB i
  obtain ⟨ht',hb'⟩ := endpoint h hT hB j
  rw [split20,ht,hb,ht',hb'] at t
  change _ ≤ 4 - 2 * _ - (bitCountN 5 (mask i.val &&& mask j.val) : ℤ) at t
  omega


theorem mixedExt (hs : s ∈ [101012,108566,592022]) (i : I) (j : Fin 7) :
    (∑ z : I, R b (ext i) (ext z) * valZ ((full s z.val).testBit j.val)) ≤
      cap s i.val j.val := by
  by_cases hj : j.val < 5
  · let l : Fin p.m := ⟨j.val,hj⟩
    have t := (mixed_count_bounds h l (ext i)).2
    change (∑ z : V, if (p.M.getD z.val 0).testBit j.val then R b (ext i) z else 0) ≤
      (p.hiCap (mask i.val) j.val : ℤ) at t
    rw [split20,(endpoint h hT hB i).1,(endpoint h hT hB i).2] at t
    have ht : p.M.getD pivot.val 0 = 22 := rfl
    have hb : p.M.getD partner.val 0 = 6 := rfl
    have eq (z : I) : (full s z.val).testBit j.val =
        (p.M.getD (ext z).val 0).testBit j.val := (fields s hs z).2.2.1 l
    simp_rw [eq]
    rw [ht,hb] at t
    unfold cap
    rw [if_pos hj]
    simp only [valZ,mul_ite,mul_one,mul_zero]
    unfold valZ at t
    omega
  obtain hj'|hj' : j.val = 5 ∨ j.val = 6 := by omega
  · have t := pair h (ext i) pivot (ext_spec.1 i).1
    rw [split20,(endpoint h hT hB i).1, hT pivot,hT partner] at t
    have eq (z : I) : valZ ((full s z.val).testBit 5) = R b pivot (ext z) := by
      rw [(fields s hs z).2.2.2.1,hT];rfl
    simp_rw [hj',eq]
    change (∑ z : I, R b (ext i) (ext z) * R b pivot (ext z)) +
      valZ (tx i.val) * 0 + R b (ext i) partner * 0 ≤ cap s i.val 5 at t
    simpa only [mul_zero,add_zero] using t
  · have t := pair h (ext i) partner (ext_spec.1 i).2
    have hbp : R b partner pivot = 0 := (h.hA.symm _ _).trans (hT partner)
    have hbb : R b partner partner = 0 := h.hA.loopless _
    rw [split20,(endpoint h hT hB i).2, hbp,hbb] at t
    have eq (z : I) : valZ ((full s z.val).testBit 6) = R b partner (ext z) := by
      rw [(fields s hs z).2.2.2.2,hB];rfl
    simp_rw [hj',eq]
    change (∑ z : I, R b (ext i) (ext z) * R b partner (ext z)) +
      R b (ext i) pivot * 0 + valZ (bx s i.val) * 0 ≤ cap s i.val 6 at t
    simpa only [mul_zero,add_zero] using t

end Five.Forced
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
