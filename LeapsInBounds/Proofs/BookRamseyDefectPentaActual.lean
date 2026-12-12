module

public import LeapsInBounds.Proofs.BookRamseyDefectPentaData

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

private def demand (x : V) (j : I) : ℤ := q.hiCap (mask x) j.val

private def rho (x : V) : ℤ := q.rho x
private def theta (x : V) (i : I) : ℤ := q.baseTheta x i

private theorem tight : ∀ j : I, q.rem j.val = 0 := by decide +kernel

private theorem split_col : ∀ j : I, col j = S j ∪ (T ∩ col j) ∧
    Disjoint (S j) (T ∩ col j) := by decide +kernel

private theorem split_ct (r : Mat) (x : V) (j : I) :
    ct r x (col j) = ct r x (S j) + ct r x (T ∩ col j) := by
  unfold ct
  conv_lhs => rw [(split_col j).1, Finset.sum_union (split_col j).2]

/-- Counting high neighbours once by attachments and once by vertices
gives two extra incidences for each triple neighbour. -/
private theorem sum_ct (r : Mat) (x : V) :
    (∑ j, ct r x (col j)) = (∑ w, r x w) + 2 * ct r x T := by
  have weights : ∀ w : V, (∑ i : I, if (mask w).testBit i.val then (1 : ℤ) else 0) =
      1 + (if w ∈ T then 2 else 0) := by decide +kernel
  have colsum (i : I) : ct r x (col i) =
      ∑ w : V, (if (mask w).testBit i.val then (1 : ℤ) else 0) * r x w := by
    simp only [ct, col, Finset.sum_filter, ite_mul, one_mul, zero_mul]
  simp_rw [colsum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, weights, add_mul, one_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
  simp [ct]

private theorem cross_check : ∀ i j : I,
    (∑ x ∈ S i, demand x j) - (∑ z ∈ T ∩ col j, demand z i) =
    (if i = j ∨ far i j then 4 else 3) := by decide +kernel

private theorem crossing (r : Mat) (sym : ∀ x y, r x y = r y x)
    (hc : ∀ x j, ct r x (col j) = demand x j)
    (hs : ∀ x ∈ T, ∀ j, ct r x (S j) = demand x j) (i j : I) :
    (∑ x ∈ S i, ct r x (S j)) = (if i = j ∨ far i j then 4 else 3) := by
  rw [← cross_check]
  have h (x) : ct r x (S j) = demand x j - ct r x (T ∩ col j) := by
    rw [← hc, split_ct]; omega
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  congr 1
  unfold ct
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  rw [← hs z (Finset.mem_inter.mp hz).1 i]
  exact Finset.sum_congr rfl (fun _ _ => sym _ _)

variable {A : Fin 25 → Fin 25 → ℤ}
    {α : Fin q.m ≃ {u // u ∈ lowVertices A}}
    {β : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

private theorem mix_zero (h : RealizedQuot q A α β) (j : I) (x : V) :
    deficit 2 9 A (α j).1 (β x).1 = 0 := by
  have he := rem_eq_mix_sum h j
  rw [tight, Nat.cast_zero] at he
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => deficit_nonnegative h.hA _ _)).mp
    he.symm x (Finset.mem_univ x)

private theorem mix_count (h : RealizedQuot q A α β) (x : V) (i : I) :
    ct (fun u w => A (β u).1 (β w).1) x (col i) = demand x i := by
  have H := mix_eq_hiCap_sub h i x
  rw [mix_zero h] at H
  unfold ct col
  rw [Finset.sum_filter]
  exact (sub_eq_zero.mp H.symm).symm

private theorem triples (h : RealizedQuot q A α β) (x : V) :
    ct (fun u w => A (β u).1 (β w).1) x T = if x ∈ T then 0 else 2 := by
  have eq : ∀ v : V, (∑ i, demand v i) - (9 - bitCountN 5 (mask v)) =
      2 * (if v ∈ T then 0 else 2) := by decide +kernel
  have H := sum_ct (fun u w => A (β u).1 (β w).1) x
  simp_rw [mix_count h] at H
  have hd := high_deg_eq_9 h.hdeg β x
  obtain ⟨hl,hc⟩ := low_high_disjoint_cover A
  unfold deg at hd
  have hs := Finset.sum_union hl (f := A (β x).1)
  rw [hc] at hs
  rw [hs, mv_deg_eq h x, sum_over_H β] at hd
  change (bitCountN 5 (mask x) : ℤ) + (∑ w : V, A (β x).1 (β w).1) = 9 at hd
  have := eq x
  omega

private theorem column (h : RealizedQuot q A α β) (x : V) (j : I) :
    ct (fun u w => deficit 2 9 A (β u).1 (β w).1) x (col j) = q.baseTheta x j := by
  have H := quotient_column_bounds h x j
  dsimp only at H
  have hzero (i : Fin q.m) : deficit 2 9 A (α i).1 (β x).1 = 0 := mix_zero h i x
  simp only [hzero, mix_zero h j x, tight j, mul_zero, Finset.sum_const_zero, Nat.cast_zero, add_zero,
    sub_zero] at H
  unfold ct col
  rw [Finset.sum_filter]
  have F := le_antisymm H.2 H.1
  simp only [QModel.incM, ite_mul, one_mul, zero_mul] at F
  exact F

private theorem cap_actual (h : RealizedQuot q A α β) (x y : V) (hne : x ≠ y) :
    dot (fun u w => A (β u).1 (β w).1) x y + 2 * A (β x).1 (β y).1 +
      deficit 2 9 A (β x).1 (β y).1 = 4 - (bitCountN 5 (mask x &&& mask y) : ℤ) := by
  obtain ⟨hd,hc⟩ := low_high_disjoint_cover A
  have H := high_pair_deficit_formula h.hA hd hc
    (fun he => hne (β.injective (Subtype.ext he))) (high_deg_eq_9 h.hdeg β x)
    (high_deg_eq_9 h.hdeg β y)
  have hl : (∑ i ∈ lowVertices A, A i (β x).1 * A i (β y).1) =
      (bitCountN q.m (mask x &&& mask y) : ℤ) := by
    rw [sum_over_L α, bitCountN_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.hM_spec i x, h.hM_spec i y, Nat.testBit_and]
    unfold mask
    cases (q.M.getD x.val 0).testBit i.val <;>
      cases (q.M.getD y.val 0).testBit i.val <;> simp
  rw [hl, sum_over_H β] at H
  change deficit 2 9 A (β x).1 (β y).1 =
    4 - 2 * A (β x).1 (β y).1 - (bitCountN 5 (mask x &&& mask y) : ℤ) -
    dot (fun u w => A (β u).1 (β w).1) x y at H
  omega

theorem actual (h : RealizedQuot q A α β) :
    Laws (fun x y => A (β x).1 (β y).1) (fun x y => deficit 2 9 A (β x).1 (β y).1) := by
  let r : Mat := fun x y => A (β x).1 (β y).1
  have tT : ∀ i, t i ∈ T := by decide +kernel
  have zero (v : V) (hv : v ∈ T) (z : V) (hz : z ∈ T) : r v z = 0 := by
    have H : ct r v T = 0 := (triples h v).trans (if_pos hv)
    have nonneg (y) (_ : y ∈ T) : 0 ≤ r v y := by
      unfold r; rcases h.hA.binary (β v).1 (β y).1 with ha|ha <;> omega
    exact (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp H z hz
  have touch (v : V) (hv : v ∈ T) (j : I) : ct r v (S j) = demand v j := by
    have H : ct r v (col j) = demand v j := mix_count h v j
    have h0 : ct r v (T ∩ col j) = 0 :=
      Finset.sum_eq_zero (fun z hz => zero v hv z (Finset.mem_inter.mp hz).1)
    rw [split_ct, h0, add_zero] at H
    exact H
  refine ⟨fun _ _ => h.hA.binary _ _, fun _ _ => h.hA.symm _ _, fun _ => h.hA.loopless _,
    fun _ _ => deficit_nonnegative h.hA _ _, cap_actual h, ?_, ?_, ?_, ?_,
    fun i => zero (t i) (tT i), ?_, crossing r (fun _ _ => h.hA.symm _ _) (mix_count h) touch⟩
  · intro i x hx
    have hr : ∀ j : I, ∀ v : V, v ∈ S j → rho v = 3 := by decide +kernel
    have H := quotient_row_budget h x
    have hzero (k : Fin q.m) : deficit 2 9 A (α k).1 (β x).1 = 0 := mix_zero h k x
    have hrx : q.rho x = 3 := hr i x hx
    simp only [hzero, hrx, Finset.sum_const_zero, sub_zero] at H
    exact H
  · intro i x hx j
    have he : ∀ k : I, ∀ v : V, v ∈ S k → ∀ l : I, theta v l = 1 := by decide +kernel
    exact (column h x j).trans (he i x hx j)
  · intro i x hx
    have he : ∀ k, ∀ v ∈ S k, v ∉ T := by decide +kernel
    exact (triples h x).trans (if_neg (he i x hx))
  · intro i x hx j
    have he : ∀ k, ∀ v ∈ S k, ∀ l, demand v l = (if far k l then 3 else 2) := by decide +kernel
    exact (mix_count h x j).trans (he i x hx j)
  · intro i j
    have he : ∀ k l, demand (t k) l = (if k = l then 0 else if far k l then 2 else 1) :=
      by decide +kernel
    exact (touch (t i) (tT i) j).trans (he i j)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
