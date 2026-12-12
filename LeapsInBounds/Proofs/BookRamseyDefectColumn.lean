module

public import LeapsInBounds.Proofs.BookRamseyDefectQuotient

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

/-! Signed column inequalities. Each positive multiplier uses the lower
commutator bound, each negative multiplier the upper one. The high diagonal
is zero, so a multiplier bound is needed only away from the chosen vertex. -/

def QModel.incM (q : QModel) (w : Fin q.n) (i : Fin q.m) : ℤ :=
  if (q.M.getD w.val 0).testBit i.val then 1 else 0

def QModel.incK (q : QModel) (i j : Fin q.m) : ℤ :=
  if (q.K.getD i.val 0).testBit j.val then 1 else 0

def QModel.baseTheta (q : QModel) (v : Fin q.n) (i : Fin q.m) : ℤ :=
  (bitCountN q.m (q.M.getD v.val 0) : ℤ) - bitCountN q.m (q.K.getD i.val 0) + 2 +
    ∑ j : Fin q.m, q.incM v j * (q.qEntry i.val j.val : ℤ)

def QModel.rho (q : QModel) (v : Fin q.n) : ℤ :=
  6 - (q.m : ℤ) + 2 * bitCountN q.m (q.M.getD v.val 0)

variable {q : QModel} {A : Fin 25 → Fin 25 → ℤ}
  {α : Fin q.m ≃ {u // u ∈ lowVertices A}}
  {β : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

set_option maxHeartbeats 800000 in
theorem quotient_column_bounds (h : RealizedQuot q A α β) (v : Fin q.n) (i : Fin q.m) :
    let μ := fun j : Fin q.m => deficit 2 9 A (α j).1 (β v).1
    let θ := q.baseTheta v i + μ i - ∑ j : Fin q.m, q.incK i j * μ j
    let col := ∑ w : Fin q.n, q.incM w i * deficit 2 9 A (β v).1 (β w).1
    θ ≤ col ∧ col ≤ θ + q.rem i.val - μ i := by
  obtain ⟨hd, hc⟩ := low_high_disjoint_cover A
  have H := commutator_column_bounds h.hA h.hdeg hd hc rfl (α i).2 (β v).2
  dsimp only at H ⊢
  have h₁ (j : Fin q.m) : A (β v).1 (α j).1 = q.incM v j :=
    (h.hA.symm _ _).trans (h.hM_spec j v)
  rw [mv_deg_eq h v, k_deg_eq h i, sum_over_L α, sum_over_L α,
    sum_over_H β, sum_over_H β, ← rem_eq_mix_sum h i] at H
  simp_rw [h₁, ← qEntry_eq_deficit h, h.hK_spec i, h.hM_spec i] at H
  unfold QModel.baseTheta
  rw [add_right_comm _ (∑ j : Fin q.m, q.incM v j * (q.qEntry i.val j.val : ℤ))
    (deficit 2 9 A (α i).1 (β v).1)]
  exact H

theorem quotient_row_budget (h : RealizedQuot q A α β) (v : Fin q.n) :
    (∑ w : Fin q.n, deficit 2 9 A (β v).1 (β w).1) =
    q.rho v - ∑ i : Fin q.m, deficit 2 9 A (α i).1 (β v).1 := by
  obtain ⟨hd, hc⟩ := low_high_disjoint_cover A
  have H := high_row_deficit_budget h.hA h.hdeg hd hc rfl (β v).2
  rw [sum_over_H β, card_L_eq α, mv_deg_eq h v, sum_over_L α] at H
  exact H

def QModel.columnCost (q : QModel) (v : Fin q.n) (t : Fin q.m → ℤ) : ℤ :=
  ∑ i : Fin q.m, (t i * q.baseTheta v i + min (t i) 0 * q.rem i.val)

private theorem signed_bound {t a b d u c : ℤ}
    (lo : a + d - b ≤ c) (hi : c ≤ a + d - b + u - d) :
    t * a + min t 0 * u + max t 0 * d - t * b ≤ t * c := by
  rcases le_total t 0 with ht | ht
  · rw [min_eq_left ht, max_eq_right ht]
    linarith only [mul_le_mul_of_nonpos_left hi ht]
  · rw [min_eq_right ht, max_eq_left ht]
    linarith only [mul_le_mul_of_nonneg_left lo ht]

theorem RealizedQuot.signed_columns (h : RealizedQuot q A α β) (v : Fin q.n)
    (t : Fin q.m → ℤ) (k : ℤ)
    (hH : ∀ w : Fin q.n, w ≠ v → (∑ i : Fin q.m, t i * q.incM w i) ≤ k)
    (hK : ∀ j : Fin q.m, (∑ i : Fin q.m, t i * q.incK i j) ≤ k + max (t j) 0) :
    q.columnCost v t ≤ k * q.rho v := by
  let μ := fun j : Fin q.m => deficit 2 9 A (α j).1 (β v).1
  let D := fun w : Fin q.n => deficit 2 9 A (β v).1 (β w).1
  have hhi : (∑ i, t i * ∑ w, q.incM w i * D w) ≤ k * (q.rho v - ∑ j, μ j) := by
    change _ ≤ k * (q.rho v - ∑ j, deficit 2 9 A (α j).1 (β v).1)
    rw [← quotient_row_budget h v, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro w _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    by_cases hw : w = v
    · subst w
      simp [D, deficit_diag h.hA]
    exact mul_le_mul_of_nonneg_right (hH w hw) (deficit_nonnegative h.hA _ _)
  have hlo : (∑ i, t i * ∑ j, q.incK i j * μ j) ≤
      k * (∑ j, μ j) + ∑ j, max (t j) 0 * μ j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hK j) (deficit_nonnegative h.hA _ _)
  have hsum : q.columnCost v t + (∑ i, max (t i) 0 * μ i) -
      (∑ i, t i * ∑ j, q.incK i j * μ j) ≤ ∑ i, t i * ∑ w, q.incM w i * D w := by
    unfold QModel.columnCost
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have H := quotient_column_bounds h v i
    exact signed_bound H.1 H.2
  rw [mul_sub] at hhi
  omega

/-- A design in low/high label order, and a single signed cut witness.
The two key fields record the generator's family and index only. -/
structure ColumnCase where
  m : ℕ
  family : ℕ
  idx : ℕ
  K : List ℕ
  M : List ℕ
  v : Fin (25 - m)
  t : List ℤ
  k : ℤ

def ColumnCase.model (c : ColumnCase) (g : ℕ) : QModel := ⟨c.m, g, c.K, c.M⟩
def ColumnCase.weight (c : ColumnCase) (i : Fin c.m) := c.t.getD i.val 0

def ColumnCase.check (c : ColumnCase) : Bool :=
  let p := c.model 0
  let t := c.weight
  ((List.finRange p.n).all fun w => decide (w.val = c.v.val ∨ (∑ i, t i * p.incM w i) ≤ c.k)) &&
  ((List.finRange p.m).all fun j => decide ((∑ i, t i * p.incK i j) ≤ c.k + max (t j) 0)) &&
  decide (c.k * p.rho c.v < p.columnCost c.v t)

theorem ColumnCase.exclude (c : ColumnCase) (ok : c.check = true) (g : ℕ)
    (a : Fin (c.model g).m ≃ {u // u ∈ lowVertices A})
    (b : Fin (c.model g).n ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot (c.model g) A a b := by
  intro hr
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have hc := hr.signed_columns c.v c.weight c.k
    (fun w hw => (ok.1.1 w (List.mem_finRange w)).resolve_left (fun he => hw (Fin.ext he)))
    (fun j => ok.1.2 j (List.mem_finRange j))
  exact (not_lt_of_ge hc) ok.2

def columnCases : List ColumnCase := [
  ⟨3, 1, 1, [6,5,3], [0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,4,4,4,4,4,4], ⟨15, by decide⟩, [1,1,1], 1⟩,
  ⟨5, 0, 1, [30,17,9,5,3], [0,2,2,3,4,4,4,5,6,8,8,8,9,10,16,16,16,17,18,28], ⟨0, by decide⟩, [0,-1,-1,-1,-1], -1⟩,
  ⟨5, 1, 1, [24,20,10,5,3], [0,0,0,0,3,4,5,6,6,8,9,9,10,12,16,17,17,18,18,28], ⟨19, by decide⟩, [1,1,1,1,1], 2⟩,
  ⟨5, 1, 2, [24,20,10,5,3], [0,0,0,0,2,3,4,5,6,9,9,10,12,12,16,17,17,18,22,24], ⟨18, by decide⟩, [1,1,1,1,1], 2⟩,
  ⟨5, 1, 12, [24,20,10,5,3], [0,1,1,2,2,3,4,4,4,8,8,8,13,14,16,16,17,18,22,25], ⟨0, by decide⟩, [-1,-1,-1,-1,-1], -1⟩,
  ⟨5, 2, 2, [26,21,10,5,3], [0,1,1,2,2,4,4,6,6,8,8,9,9,12,16,16,16,17,18,28], ⟨0, by decide⟩, [-1,-1,-1,-1,-1], -1⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem columnCases_checked : columnCases.all ColumnCase.check = true := by
  decide +kernel

theorem exclude_columnCases (c : ColumnCase) (hc : c ∈ columnCases) (g : ℕ)
    (a : Fin (c.model g).m ≃ {u // u ∈ lowVertices A})
    (b : Fin (c.model g).n ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot (c.model g) A a b :=
  c.exclude (List.all_eq_true.mp columnCases_checked c hc) g a b

end LeapsInBounds.Proofs.BookRamseyDefectQuotient

