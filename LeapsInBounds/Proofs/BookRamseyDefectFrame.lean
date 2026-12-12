module

public import LeapsInBounds.Proofs.BookRamseyDefectExcess

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

abbrev V := Fin p.n
abbrev Mat := V → V → ℤ
def B : Finset V := bitmaskToFinset p.n 448
def P : Finset V := {x,y}
def S : Finset V := bitmaskToFinset p.n 1031680
def O : Finset V := (E ∪ B) ∪ {v}

def card (s : Finset V) : ℤ := s.card
def ct (r : Mat) (z : V) (s : Finset V) := ∑ i ∈ s, r z i
def dot (r : Mat) (z w : V) := ∑ i, r z i * r w i
def m (z : V) : ℤ := bitCountN p.m (p.M.getD z.val 0)

theorem constants :
    card E = 6 ∧ card B = 3 ∧ card P = 2 ∧ card S = 10 ∧
    Disjoint E B ∧ Disjoint E P ∧ Disjoint E S ∧ Disjoint B P ∧ Disjoint B S ∧
    Disjoint P S ∧ v ∉ E ∧ v ∉ B ∧ v ∉ P ∧ v ∉ S ∧
    ∀ z : V, z ∈ E ∨ z ∈ B ∨ z ∈ P ∨ z ∈ S ∨ z = v := by decide +kernel

theorem partition (f : V → ℤ) :
    (∑ z, f z) = (∑ z ∈ E, f z) + (∑ z ∈ B, f z) +
      (∑ z ∈ P, f z) + (∑ z ∈ S, f z) + f v := by
  rw [← Finset.sum_union (show Disjoint E B by decide +kernel),
      ← Finset.sum_union (show Disjoint (E ∪ B) P by decide +kernel),
      ← Finset.sum_union (show Disjoint (E ∪ B ∪ P) S by decide +kernel)]
  rw [show E ∪ B ∪ P ∪ S = Finset.univ.erase v by decide +kernel,
      Finset.sum_erase_add _ _ (Finset.mem_univ v)]

theorem members (z : V) : z ∈ E ∨ z ∈ B ∨ z ∈ P ∨ z ∈ S ∨ z = v := by
  exact (show ∀ z : V, z ∈ E ∨ z ∈ B ∨ z ∈ P ∨ z ∈ S ∨ z = v by decide +kernel) z

theorem ct_pair (r : Mat) (z : V) : ct r z P = r z x + r z y := by
  unfold ct P
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]

theorem mass (z : V) :
    (if z ∈ E then 0 else if z ∈ P then 2 else if z = v then 3 else 1) = m z :=
  (show ∀ z : V, (if z ∈ E then 0 else if z ∈ P then 2 else if z = v then 3 else 1) = m z
    by decide +kernel) z

structure Frame (r d : Mat) : Prop where
  bit : ∀ i j, r i j = 0 ∨ r i j = 1
  sym : ∀ i j, r i j = r j i
  loop : ∀ i, r i i = 0
  nn : ∀ i j, 0 ≤ d i j
  dsym : ∀ i j, d i j = d j i
  dz : ∀ i, d i i = 0
  deg : ∀ i, (∑ j, r i j) = 9 - m i
  cap : ∀ i j, i ≠ j → dot r i j + 2*r i j ≤ 4
  capE : ∀ i j, i ∈ E → i ≠ j → dot r i j + 2*r i j + d i j = 4
  capV : ∀ j, j ≠ v → dot r v j + 2*r v j + d v j = 4 - m j
  balance : ∀ j, ct r j E + ct r j B = (if j ∈ E ∨ j ∈ S then 3 else 4) + r j v
  cost : ∀ j, demand j + ct r j P + 2*r j v ≤ ct r j E
  spare : ∀ j, j ∈ E → ct r j E = ct r j P + 2*r j v → ct d j E + ct d j B = 1
  ve : ct r v E = 4
  pe : ∀ z ∈ P, ct r z E = 3
  vp : ∀ z ∈ P, r v z = 0
  dv : ∀ z ∈ P, d v z = 1
  de : ∀ z ∈ E, d v z = 0

variable {A : Fin 25 → Fin 25 → ℤ}
    {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
    {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem actual_pair (hr : RealizedQuot p A a b) (i j : V) (hne : i ≠ j) :
    dot (fun z w => A (b z).1 (b w).1) i j + 2*A (b i).1 (b j).1 +
      deficit 2 9 A (b i).1 (b j).1 =
      4 - bitCountN p.m (p.M.getD i.val 0 &&& p.M.getD j.val 0) := by
  obtain ⟨hd,hc⟩ := low_high_disjoint_cover A
  have hl : (∑ t ∈ lowVertices A, A t (b i).1 * A t (b j).1) =
      (bitCountN p.m (p.M.getD i.val 0 &&& p.M.getD j.val 0) : ℤ) := by
    rw [sum_over_L a, bitCountN_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hr.hM_spec t i, hr.hM_spec t j, Nat.testBit_and]
    cases (p.M.getD i.val 0).testBit t.val <;>
      cases (p.M.getD j.val 0).testBit t.val <;> simp
  have H := high_pair_deficit_formula hr.hA hd hc
    (fun he => hne (b.injective (Subtype.ext he))) (high_deg_eq_9 hr.hdeg b i)
    (high_deg_eq_9 hr.hdeg b j)
  rw [hl, sum_over_H b] at H
  dsimp only [dot, V] at H ⊢
  omega

abbrev i0 : Fin p.m := ⟨0, by decide⟩
abbrev i1 : Fin p.m := ⟨1, by decide⟩
abbrev i2 : Fin p.m := ⟨2, by decide⟩

private theorem leaf_identity (f : V → ℤ) :
    (∑ w, p.incM w i1 * f w) + (∑ w, p.incM w i2 * f w) =
      (∑ w, f w) - (∑ w ∈ E, f w) - (∑ w ∈ B, f w) + f v := by
  have he : ∀ w, p.incM w i1 + p.incM w i2 = 1 - (if w ∈ E then 1 else 0) -
      (if w ∈ B then 1 else 0) + (if w = v then 1 else 0) := by decide +kernel
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul, he, add_mul, sub_mul, one_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [← Finset.sum_filter]

private theorem frame_balance (hr : RealizedQuot p A a b) (j : V) :
    emptyCount b j + (∑ z ∈ B, A (b j).1 (b z).1) =
      (if j ∈ E ∨ j ∈ S then 3 else 4) + A (b j).1 (b v).1 := by
  have leaf (i : Fin p.m) (hi : i = i1 ∨ i = i2) :
      (∑ z, p.incM z i * A (b j).1 (b z).1) =
        (p.hiCap (p.M.getD j.val 0) i.val : ℤ) := by
    have h0 : p.rem i.val = 0 := by rcases hi with rfl|rfl <;> decide +kernel
    have H := mixed_count_bounds hr i j
    simp only [QModel.loCap, h0, Nat.sub_zero] at H
    simpa only [QModel.incM, ite_mul, one_mul, zero_mul] using le_antisymm H.2 H.1
  have ref : ∀ j : V, (9 - m j) - (p.hiCap (p.M.getD j.val 0) 1 : ℤ) -
      p.hiCap (p.M.getD j.val 0) 2 = (if j ∈ E ∨ j ∈ S then 3 else 4) := by decide +kernel
  have hd := high_deg_eq_9 hr.hdeg b j
  obtain ⟨hl,hc⟩ := low_high_disjoint_cover A
  unfold deg at hd
  have hs := Finset.sum_union hl (f := A (b j).1)
  rw [hc] at hs
  rw [hs, mv_deg_eq hr j, sum_over_H b] at hd
  have H := leaf_identity (fun z => A (b j).1 (b z).1)
  rw [leaf i1 (Or.inl rfl), leaf i2 (Or.inr rfl)] at H
  rw [← ref j]
  unfold emptyCount m
  change (p.hiCap (p.M.getD j.val 0) 1 : ℤ) + p.hiCap (p.M.getD j.val 0) 2 = _ at H
  dsimp only [V] at H hd ⊢
  omega

private theorem frame_spare (hr : RealizedQuot p A a b) (j : V) (hj : j ∈ E)
    (ht : emptyCount b j = A (b j).1 (b x).1 + A (b j).1 (b y).1 + 2*A (b j).1 (b v).1) :
    (∑ z ∈ E, deficit 2 9 A (b j).1 (b z).1) + (∑ z ∈ B, deficit 2 9 A (b j).1 (b z).1) = 1 := by
  let D := fun z => deficit 2 9 A (b j).1 (b z).1
  have zero (i : Fin p.m) : deficit 2 9 A (a i).1 (b j).1 = 0 := by
    by_cases hi : i = i0
    · subst i
      have eq := mix_eq_hiCap_sub hr i0 j
      have hc := (show ∀ z ∈ E, p.hiCap (p.M.getD z.val 0) i0.val = 3 by decide +kernel) j hj
      have setEq : Finset.univ.filter (fun w : V => (p.M.getD w.val 0).testBit i0.val) =
          B ∪ P ∪ {v} := by decide +kernel
      rw [hc, ← Finset.sum_filter, setEq, Finset.sum_union (by decide +kernel),
        Finset.sum_union (by decide +kernel), Finset.sum_singleton] at eq
      unfold P at eq
      rw [Finset.sum_insert (by decide), Finset.sum_singleton] at eq
      have bal := frame_balance hr j
      rw [if_pos (Or.inl hj)] at bal
      dsimp only [V] at eq bal ht ⊢
      omega
    · have h₀ := (show ∀ i : Fin p.m, i ≠ i0 → p.rem i.val = 0 by decide +kernel) i hi
      have hs := rem_eq_mix_sum hr i
      rw [h₀, Nat.cast_zero] at hs
      exact le_antisymm ((Finset.single_le_sum (f := fun z => deficit 2 9 A (a i).1 (b z).1)
        (fun _ _ => deficit_nonnegative hr.hA _ _) (Finset.mem_univ j)).trans_eq hs.symm)
        (deficit_nonnegative hr.hA _ _)
  have col (i : Fin p.m) (hi : i ≠ i0) : (∑ z, p.incM z i * D z) = 1 := by
    have he := (show ∀ z ∈ E, ∀ i : Fin p.m, i ≠ i0 → p.baseTheta z i = 1 ∧ p.rem i.val = 0
      by decide +kernel) j hj i hi
    have H := quotient_column_bounds hr j i
    simp only [zero, he.1, he.2, mul_zero, Finset.sum_const_zero, Nat.cast_zero, add_zero, sub_zero] at H
    exact le_antisymm H.2 H.1
  have hd := quotient_row_budget hr j
  have hρ := (show ∀ z ∈ E, p.rho z = 3 by decide +kernel) j hj
  simp only [hρ, zero, Finset.sum_const_zero, sub_zero] at hd
  have H := leaf_identity D
  have hv : D v = 0 := (deficit_symm hr.hA _ _).trans ((forced_rows hr).2.2.2.2.2.2.2.2 j hj)
  rw [col i1 (by decide), col i2 (by decide), hv, show (∑ z, D z) = 3 from hd] at H
  unfold D at H
  omega

theorem actual_frame (hr : RealizedQuot p A a b) :
    Frame (fun z w => A (b z).1 (b w).1) (fun z w => deficit 2 9 A (b z).1 (b w).1) := by
  obtain ⟨hv,hx,hy,hvx,hvy,_,hdx,hdy,hde⟩ := forced_rows hr
  refine ⟨fun _ _ => hr.hA.binary _ _, fun _ _ => hr.hA.symm _ _, fun _ => hr.hA.loopless _,
    fun _ _ => deficit_nonnegative hr.hA _ _, fun _ _ => deficit_symm hr.hA _ _,
    fun _ => deficit_diag hr.hA _, ?_,?_,?_,?_,frame_balance hr,?_,?_,hv,?_,?_,?_,hde⟩
  · intro j
    have hd := high_deg_eq_9 hr.hdeg b j
    obtain ⟨hl,hc⟩ := low_high_disjoint_cover A
    unfold deg at hd
    have hs := Finset.sum_union hl (f := A (b j).1)
    rw [hc] at hs
    rw [hs, mv_deg_eq hr j, sum_over_H b] at hd
    dsimp only [m, V] at hd ⊢
    omega
  · intro i j hn
    have H := actual_pair hr i j hn
    have := deficit_nonnegative hr.hA (b i).1 (b j).1
    omega
  · intro i j hi hn
    have H := actual_pair hr i j hn
    rw [(show ∀ z ∈ E, ∀ w : V,
      bitCountN p.m (p.M.getD z.val 0 &&& p.M.getD w.val 0) = 0 by decide +kernel) i hi j] at H
    simpa using H
  · intro j hn
    have H := actual_pair hr v j (Ne.symm hn)
    rw [(show ∀ w : V, bitCountN p.m (p.M.getD v.val 0 &&& p.M.getD w.val 0) =
      bitCountN p.m (p.M.getD w.val 0) by decide +kernel) j] at H
    exact H
  · intro j
    rw [ct_pair, ← add_assoc]
    exact demand_le hr j
  · intro j hj ht
    rw [ct_pair] at ht
    exact frame_spare hr j hj ht
  · intro j hj
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    exact hx
    exact hy
  · intro j hj
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    exact hvx
    exact hvy
  · intro j hj
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    exact hdx
    exact hdy

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple

