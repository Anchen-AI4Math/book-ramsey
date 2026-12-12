module
public import LeapsInBounds.Proofs.BookRamseyDefectContactRows

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Forced

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private abbrev V := Fin p.n
private abbrev J := Fin (rootCells p).length
private abbrev Row := V → ℤ
private def label (w : V) := p.M.getD w.val 0
private def C (j : J) := bitmaskToFinset p.n ((rootCells p).getD j.val 0)
private def R (s : ℕ) (w : V) : ℤ := if s.testBit w.val then 1 else 0
private abbrev X := R 17987
private def total (f : Row) (j : J) := ∑ w ∈ C j, f w
private def shared (f g : Row) (j : J) := ∑ w ∈ C j, f w * g w

/- Each target pair attains the pigeonhole bound in every cell. -/
private def Valid (s : ℕ) (y : List ℕ) : Prop :=
  (∀ j : J, total (R s) j = y.getD j.val 0) ∧
  (∀ j : J, shared X (R s) j = max 0 (total X j + total (R s) j - (C j).card)) ∧
  (∑ j, shared X (R s) j) = 1

private instance (s : ℕ) (y : List ℕ) : Decidable (Valid s y) := by
  unfold Valid; infer_instance

private theorem valid_choices : ∀ y ∈ choices, ∃ s ∈ [101012,108566,592022], Valid s y := by
  decide +kernel

private theorem x_sums : ∀ j : J, total X j =
    (([2,0,0,0,1,0,1,1,0,1,0,0,0] : List ℕ).getD j.val 0 : ℤ) := by decide +kernel

private theorem unique_anchor : ∀ v : V,
    (label v = label pivot → v = pivot) ∧ (label v = label partner → v = partner) := by
  decide +kernel

private def binary (f : Row) := ∀ w, f w = 0 ∨ f w = 1

private theorem binary_row (s : ℕ) : binary (R s) := by
  intro w; unfold R; split <;> simp

private theorem minimum (f g : Row) (hf : binary f) (hg : binary g) (j : J) :
    max 0 (total f j + total g j - (C j).card) ≤ shared f g j := by
  unfold shared total
  refine max_le (Finset.sum_nonneg ?_) ?_
  · intro w _
    rcases hf w with h|h <;> rcases hg w with k|k <;> simp [h,k]
  · rw [show ((C j).card : ℤ) = ∑ _ ∈ C j, (1 : ℤ) by simp,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rcases hf w with h|h <;> rcases hg w with k|k <;> simp [h,k]

/- The four possible colours have multiplicities determined by the
two row sums, their intersection, and the cardinality of the cell. -/
private def colour (f g : Row) (w : V) :=
  (label w, decide (f w = 1), decide (g w = 1))

private theorem four (f g : Row) (hf : binary f) (hg : binary g) (j : J) (u v : Bool) :
    ((Finset.univ.filter fun w => colour f g w = (rootLabel p j,u,v)).card : ℤ) =
    if u then (if v then shared f g j else total f j - shared f g j)
    else (if v then total g j - shared f g j else
      (C j).card - total f j - total g j + shared f g j) := by
  have eq : (Finset.univ.filter fun w => colour f g w = (rootLabel p j,u,v)) =
      (C j).filter fun w => decide (f w = 1) = u ∧ decide (g w = 1) = v := by
    ext w
    simp only [colour, label, C, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.mk.injEq, mem_bitmaskToFinset, rootCells_hit]
    exact and_congr_left' eq_comm
  rw [eq, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, total, shared]
  cases u <;> cases v <;> simp only [Bool.false_eq_true, if_false, if_true]
  all_goals
    try rw [show ((C j).card : ℤ) = ∑ _ ∈ C j, (1 : ℤ) by simp]
    try simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases hf w with h|h <;> rcases hg w with k|k <;> norm_num [h,k]

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
  {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

private theorem shared_one (h : RealizedQuot p A a b) :
    (∑ j, shared (fun w => A (b pivot).1 (b w).1)
      (fun w => A (b partner).1 (b w).1) j) = 1 := by
  obtain ⟨hd,hc⟩ := low_high_disjoint_cover A
  have H := high_pair_deficit_formula h.hA hd hc
    (v := (b pivot).1) (w := (b partner).1)
    (fun he => (show pivot ≠ partner by decide) (b.injective (Subtype.ext he)))
    (high_deg_eq_9 h.hdeg b pivot) (high_deg_eq_9 h.hdeg b partner)
  have he : A (b pivot).1 (b partner).1 = 0 :=
    (h.hA.symm _ _).trans (missing 4 (8,18,6) (by decide) h)
  rw [sum_over_L a, sum_over_H b, he, (contact h).1] at H
  simp_rw [h.hM_spec] at H
  have low : (∑ i, p.incM pivot i * p.incM partner i) = 2 := by decide +kernel
  unfold QModel.incM at low
  rw [low] at H
  unfold shared C
  rw [partition_sum (q := p) h.partition]
  simp only [mul_zero, sub_zero] at H
  change (1 : ℤ) = 4 - 2 - (∑ z, A (b pivot).1 (b z).1 * A (b partner).1 (b z).1) at H
  exact (show (∑ z, A (b pivot).1 (b z).1 * A (b partner).1 (b z).1) = 1 by omega)

theorem transport (h : RealizedQuot p A a b) :
    ∃ (b' : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) (s : ℕ),
      s ∈ [101012,108566,592022] ∧ RealizedQuot p A a b' ∧
      (∀ i : Fin p.n, A (b' pivot).1 (b' i).1 = if (17987 : ℕ).testBit i.val then 1 else 0) ∧
      (∀ i : Fin p.n, A (b' partner).1 (b' i).1 = if s.testBit i.val then 1 else 0) := by
  let f : Row := fun w => A (b pivot).1 (b w).1
  let g : Row := fun w => A (b partner).1 (b w).1
  have hf : binary f := fun _ => h.hA.binary _ _
  have hg : binary g := fun _ => h.hA.binary _ _
  obtain ⟨s,hs,hg',hmin,hone⟩ := valid_choices _ (three h)
  have F (j : J) : total X j = total f j := by
    rw [x_sums, ← counts h]
    exact highCounts_eq_sum h _ _ _
  have G (j : J) : total (R s) j = total g j :=
    (hg' j).trans (highCounts_eq_sum h _ _ _)
  have L (j : J) : shared X (R s) j ≤ shared f g j := by
    rw [hmin j, F, G]; exact minimum f g hf hg j
  have equal : ∑ j, (shared f g j - shared X (R s) j) = 0 := by
    rw [Finset.sum_sub_distrib, hone]
    exact sub_eq_zero.mpr (shared_one h)
  have E (j : J) : shared X (R s) j = shared f g j :=
    (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (L j))).mp equal j (Finset.mem_univ _))).symm
  have eq (t : ℕ × Bool × Bool) :
      (Finset.univ.filter fun w => colour X (R s) w = t).card =
      (Finset.univ.filter fun w => colour f g w = t).card := by
    obtain ⟨m,u,v⟩ := t
    by_cases hm : ∃ w, label w = m
    · obtain ⟨w,rfl⟩ := hm
      obtain ⟨j,hj,_⟩ := h.partition.2.2 w
      have hj' : rootLabel p j = label w := (rootCells_hit p j w).mp hj
      apply Int.ofNat_inj.mp
      rw [← hj', four X (R s) (binary_row _) (binary_row _), four f g hf hg, F, G, E]
    · push Not at hm
      simp [colour, hm]
  obtain ⟨σ,hσ⟩ := LabelFiberTransport.exists_equiv_of_fiber_counts
    (colour X (R s)) (colour f g) eq
  have keep (w) : label (σ w) = label w := congrArg Prod.fst (hσ w)
  have hp := (unique_anchor _).1 (keep pivot)
  have hb := (unique_anchor _).2 (keep partner)
  refine ⟨σ.trans b,s,hs,⟨h.hm_bounds,h.hKlen,h.hMlen,h.hA,h.hdeg,h.hK_spec,?_⟩,?_,?_⟩
  · intro i w
    change A (a i).1 (b (σ w)).1 = _
    have hw := keep w
    unfold label at hw
    rw [h.hM_spec, hw]
  · intro w
    change A (b (σ pivot)).1 (b (σ w)).1 = X w
    rw [hp]
    change f (σ w) = X w
    have hw := congrArg (fun t => t.2.1) (hσ w)
    change decide (f (σ w) = 1) = decide (X w = 1) at hw
    rcases hf (σ w) with e|e <;> rcases binary_row 17987 w with r|r <;>
      simp [X,e,r] at hw ⊢
  · intro w
    change A (b (σ partner)).1 (b (σ w)).1 = R s w
    rw [hb]
    change g (σ w) = R s w
    have hw := congrArg (fun t => t.2.2) (hσ w)
    change decide (g (σ w) = 1) = decide (R s w = 1) at hw
    rcases hg (σ w) with e|e <;> rcases binary_row s w with r|r <;>
      simp [e,r] at hw ⊢

#print axioms transport
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Forced
