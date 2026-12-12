module

public import LeapsInBounds.Proofs.BookRamseyDefectColumn

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

/-! Tight mixed budgets turn the column intervals into equalities. We may
then transfer slack across a high pair using symmetry of its deficit. -/

private theorem symm_bound {n : ℕ} (D F : Fin n → Fin n → ℤ)
    (hn : ∀ i j, 0 ≤ D i j) (hs : ∀ i j, D i j = D j i)
    (hz : ∀ i, D i i = 0) (hf : ∀ i j, i ≠ j → F i j + F j i ≤ 0) :
    ∑ i, ∑ j, F i j * D i j ≤ 0 := by
  have ht : ∑ i, ∑ j, (F i j + F j i) * D i j ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    by_cases h : i = j
    · subst i; simp [hz]
    exact mul_nonpos_of_nonpos_of_nonneg (hf i j h) (hn i j)
  have he : ∑ i, ∑ j, F j i * D i j = ∑ i, ∑ j, F i j * D i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
  simp_rw [add_mul, Finset.sum_add_distrib] at ht
  omega

variable {q : QModel} {A : Fin 25 → Fin 25 → ℤ}
  {α : Fin q.m ≃ {u // u ∈ lowVertices A}}
  {β : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def QModel.charge (q : QModel) (t : Fin q.n → Fin q.m → ℤ) (k : Fin q.n → ℤ)
    (v w : Fin q.n) : ℤ :=
  (∑ i, t v i * q.incM w i) - k v

def QModel.net (q : QModel) (t : Fin q.n → Fin q.m → ℤ) (k : Fin q.n → ℤ) : ℤ :=
  ∑ v, ((∑ i, t v i * q.baseTheta v i) - k v * q.rho v)

theorem RealizedQuot.symm_columns (hr : RealizedQuot q A α β)
    (h0 : ∀ i : Fin q.m, q.rem i.val = 0)
    (t : Fin q.n → Fin q.m → ℤ) (k : Fin q.n → ℤ)
    (hf : ∀ v w, v ≠ w → q.charge t k v w + q.charge t k w v ≤ 0) :
    q.net t k ≤ 0 := by
  let D := fun v w : Fin q.n => deficit 2 9 A (β v).1 (β w).1
  have hμ (i : Fin q.m) (v : Fin q.n) : deficit 2 9 A (α i).1 (β v).1 = 0 := by
    have hs := rem_eq_mix_sum hr i
    rw [h0 i, Nat.cast_zero] at hs
    have hl := Finset.single_le_sum (f := fun w => deficit 2 9 A (α i).1 (β w).1)
      (fun _ _ => deficit_nonnegative hr.hA _ _) (Finset.mem_univ v)
    exact le_antisymm (hl.trans_eq hs.symm) (deficit_nonnegative hr.hA _ _)
  have hρ (v : Fin q.n) : q.rho v = ∑ w, D v w := by
    simpa only [D, hμ, Finset.sum_const_zero, sub_zero] using (quotient_row_budget hr v).symm
  have hθ (v : Fin q.n) (i : Fin q.m) : q.baseTheta v i = ∑ w, q.incM w i * D v w := by
    have H := quotient_column_bounds hr v i
    simp only [hμ, h0, mul_zero, Finset.sum_const_zero, sub_zero, Nat.cast_zero, add_zero] at H
    exact le_antisymm H.1 H.2
  have hd := symm_bound D (q.charge t k)
    (fun _ _ => deficit_nonnegative hr.hA _ _)
    (fun _ _ => deficit_symm hr.hA _ _)
    (fun _ => deficit_diag hr.hA _) hf
  apply le_trans (le_of_eq ?_) hd
  unfold QModel.net
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [hθ, hρ, Finset.mul_sum, QModel.charge, sub_mul, Finset.sum_mul,
    Finset.sum_sub_distrib, mul_assoc]
  rw [Finset.sum_comm]

structure SymmCase where
  idx : ℕ
  M : List ℕ
  rows : List (ℤ × List ℤ)

def SymmCase.model (c : SymmCase) (g : ℕ) : QModel := ⟨5, g, [24,20,10,5,3], c.M⟩
def SymmCase.t (c : SymmCase) (v : Fin 20) (i : Fin 5) :=
  (c.rows.getD v.val (0, [])).2.getD i.val 0
def SymmCase.k (c : SymmCase) (v : Fin 20) := (c.rows.getD v.val (0, [])).1

def SymmCase.check (c : SymmCase) : Bool :=
  let p := c.model 0
  ((List.finRange p.m).all fun i => p.rem i.val == 0) &&
  ((List.finRange p.n).all fun v => (List.finRange p.n).all fun w =>
    decide (v = w ∨ p.charge c.t c.k v w + p.charge c.t c.k w v ≤ 0)) &&
  decide (0 < p.net c.t c.k)

theorem SymmCase.exclude (c : SymmCase) (ok : c.check = true) (g : ℕ)
    (a : Fin (c.model g).m ≃ {u // u ∈ lowVertices A})
    (b : Fin (c.model g).n ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot (c.model g) A a b := by
  intro hr
  simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  have hc := hr.symm_columns (fun i => ok.1.1 i (List.mem_finRange i)) c.t c.k
    (fun v w hw => (ok.1.2 v (List.mem_finRange v) w (List.mem_finRange w)).resolve_left hw)
  exact (not_lt_of_ge hc) ok.2

def symmCases : List SymmCase := [
  ⟨5, [0,0,0,1,2,4,5,6,6,8,8,9,11,12,16,17,17,18,18,28],
    [(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(1,[0,0,1,-1,1]),(2,[2,2,0,2,0]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]⟩,
  ⟨6, [0,0,0,1,2,4,5,6,6,8,9,9,10,12,16,16,17,18,19,28],
    [(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(1,[1,1,0,0,-1]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(2,[0,0,2,2,2])]⟩,
  ⟨9, [0,0,1,2,2,4,4,4,7,8,8,9,9,14,16,17,17,18,18,28],
    [(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(1,[1,1,1,0,0]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[0,0,-1,0,0]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(1,[0,0,1,1,1])]⟩,
  ⟨11, [0,0,1,2,2,4,4,5,6,8,8,9,9,14,16,16,17,18,19,28],
    [(0,[-1,-2,-2,0,0]),(0,[-1,-2,-2,0,0]),(-1,[0,-3,-1,-1,-1]),(-2,[0,-2,-2,-2,-2]),(-2,[0,-2,-2,-2,-2]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(-4,[0,0,-4,-4,-4]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(8,[0,0,8,8,8])]⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem symmCases_checked : symmCases.all SymmCase.check = true := by
  decide +kernel

theorem exclude_symmCases (c : SymmCase) (hc : c ∈ symmCases) (g : ℕ)
    (a : Fin (c.model g).m ≃ {u // u ∈ lowVertices A})
    (b : Fin (c.model g).n ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot (c.model g) A a b :=
  c.exclude (List.all_eq_true.mp symmCases_checked c hc) g a b

end LeapsInBounds.Proofs.BookRamseyDefectQuotient

