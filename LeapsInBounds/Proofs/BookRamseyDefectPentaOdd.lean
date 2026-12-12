module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaJoin
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {q : QModel} {A : Fin 25 → Fin 25 → ℤ}
  {α : Fin q.m ≃ {u // u ∈ lowVertices A}}
  {β : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

/-- An odd sum of budgets cannot be supported inside a set of high
vertices if every possible outward term vanishes in a tight column. -/
theorem RealizedQuot.closed_even (hr : RealizedQuot q A α β)
    (h0 : ∀ i : Fin q.m, q.rem i.val = 0) (s : Finset (Fin q.n))
    (out : ∀ v ∈ s, ∀ w ∉ s, ∃ i, q.incM w i = 1 ∧ q.baseTheta v i = 0) :
    (∑ v ∈ s, q.rho v) % 2 = 0 := by
  let D := fun v w : Fin q.n => deficit 2 9 A (β v).1 (β w).1
  have hμ (i : Fin q.m) (v : Fin q.n) : deficit 2 9 A (α i).1 (β v).1 = 0 := by
    have hs := rem_eq_mix_sum hr i
    rw [h0 i, Nat.cast_zero] at hs
    have hl := Finset.single_le_sum (f := fun w => deficit 2 9 A (α i).1 (β w).1)
      (fun _ _ => deficit_nonnegative hr.hA _ _) (Finset.mem_univ v)
    exact le_antisymm (hl.trans_eq hs.symm) (deficit_nonnegative hr.hA _ _)
  have hρ (v : Fin q.n) : q.rho v = ∑ w, D v w := by
    simpa only [D, hμ, Finset.sum_const_zero, sub_zero] using (quotient_row_budget hr v).symm
  have localSum (v) (hv : v ∈ s) : q.rho v = ∑ w ∈ s, D v w := by
    rw [hρ]
    symm
    refine Finset.sum_subset (Finset.subset_univ s) ?_
    intro w _ hw
    obtain ⟨i,hit,z⟩ := out v hv w hw
    have H := (quotient_column_bounds hr v i).2
    simp only [hμ,h0,z,mul_zero,Finset.sum_const_zero,sub_zero,Nat.cast_zero,add_zero] at H
    have le := Finset.single_le_sum (f := fun u => q.incM u i * D v u)
      (fun u _ => mul_nonneg (by unfold QModel.incM; split <;> decide)
        (deficit_nonnegative hr.hA _ _)) (Finset.mem_univ w)
    rw [hit,one_mul] at le
    exact le_antisymm (le.trans H) (deficit_nonnegative hr.hA _ _)
  let g := fun v w => if v < w then D v w else 0
  have pair (v w) : D v w = g v w + g w v := by
    rcases lt_trichotomy v w with lt|e|gt
    · simp [g,lt,not_lt_of_ge lt.le]
    · subst w; simp [g,D,deficit_diag hr.hA]
    · simp [g,gt,not_lt_of_ge gt.le]
      exact deficit_symm hr.hA _ _
  have eq : (∑ v ∈ s, q.rho v) = (∑ v ∈ s, ∑ w ∈ s, g v w) + ∑ w ∈ s, ∑ v ∈ s, g v w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [localSum v hv,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => pair v w
  have flip : (∑ w ∈ s, ∑ v ∈ s, g v w) = ∑ v ∈ s, ∑ w ∈ s, g v w := Finset.sum_comm
  rw [eq,flip]
  omega

namespace Five

def oddCases : List Design := [designs[11],designs[12],designs[15]]
def closedTest (c : Design) : Bool :=
  let q := c.model
  let s : Finset (Fin q.n) := Finset.univ.filter fun v => q.M.getD v.val 0 = 0
  ((List.finRange q.m).all fun i => q.rem i.val == 0) &&
  ((List.finRange q.n).all fun v => if v ∈ s then
    (List.finRange q.n).all fun w => if w ∈ s then true else
      (List.finRange q.m).any fun i => q.incM w i == 1 && q.baseTheta v i == 0
    else true) && decide ((∑ v ∈ s, q.rho v) % 2 ≠ 0)

set_option maxHeartbeats 5000000 in
theorem closedChecks : oddCases.all closedTest = true := by decide +kernel

theorem exclude_odd (c : Design) (hc : c ∈ oddCases) : ¬ Occurs A c := by
  rintro ⟨a,b,hr,_⟩
  have ok := List.all_eq_true.mp closedChecks c hc
  simp only [closedTest,Bool.and_eq_true,List.all_eq_true,
    List.mem_finRange,forall_const,beq_iff_eq,decide_eq_true_eq] at ok
  apply ok.2
  refine hr.closed_even ok.1.1 _ ?_
  intro v hv w hw
  have e := ok.1.2 v
  rw [if_pos hv] at e
  have h := List.all_eq_true.mp e w (List.mem_finRange w)
  rw [if_neg hw] at h
  simpa only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,beq_iff_eq] using h

def nine : List Design :=
  [designs[0], designs[16], designs[18], designs[26], designs[27], designs[29],
   designs[31], designs[33], designs[36]]

set_option maxHeartbeats 3000000 in
theorem cover_110_nine (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 110) : ∃ c ∈ nine, Occurs A c := by
  obtain ⟨c,hc,occ⟩ := cover_110_twelve h d edges
  have sub : c ∈ oddCases ∨ c ∈ nine := by
    simp only [twelve,oddCases,nine,List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    tauto
  exact ⟨c,sub.resolve_left (fun e => exclude_odd c e occ),occ⟩

#print axioms RealizedQuot.closed_even
#print axioms exclude_odd
#print axioms cover_110_nine
end Five
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
