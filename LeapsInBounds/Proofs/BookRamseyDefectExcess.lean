module

public import LeapsInBounds.Proofs.BookRamseyDefectPairs
public import LeapsInBounds.Proofs.BookRamseyDefectThreeCover

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {q : QModel} {A : Fin 25 → Fin 25 → ℤ}
  {α : Fin q.m ≃ {u // u ∈ lowVertices A}}
  {β : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def QModel.excess (q : QModel) (w : Fin q.n) : ℤ := (∑ i, q.incM w i) - 1

/-- For three low vertices, the total of the column lower bounds minus
the row budget has nonnegative coefficients on all mixed deficits. -/
theorem RealizedQuot.deficit_excess (h : RealizedQuot q A α β) (v : Fin q.n)
    (hK : ∀ j, (∑ i, q.incK i j) ≤ 2) :
    (∑ i, q.baseTheta v i) - q.rho v ≤
      ∑ w, q.excess w * deficit 2 9 A (β v).1 (β w).1 := by
  let μ := fun j : Fin q.m => deficit 2 9 A (α j).1 (β v).1
  let D := fun w : Fin q.n => deficit 2 9 A (β v).1 (β w).1
  have hu : (∑ i, ∑ j, q.incK i j * μ j) ≤ 2 * ∑ j, μ j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hK j) (deficit_nonnegative h.hA _ _)
  have hl : (∑ i, (q.baseTheta v i + μ i - ∑ j, q.incK i j * μ j)) ≤
      ∑ i, ∑ w, q.incM w i * D w :=
    Finset.sum_le_sum fun i _ => (quotient_column_bounds h v i).1
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hl
  have hd : (∑ w, D w) = q.rho v - ∑ j, μ j := quotient_row_budget h v
  change _ ≤ ∑ w, q.excess w * D w
  simp_rw [QModel.excess, sub_mul, one_mul, Finset.sum_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  omega

/-- The same weights on ordinary counts supply an upper bound. -/
theorem RealizedQuot.adj_excess (h : RealizedQuot q A α β) (v : Fin q.n) :
    (∑ w, q.excess w * A (β v).1 (β w).1) ≤
      (∑ i : Fin q.m, (q.hiCap (q.M.getD v.val 0) i.val : ℤ)) -
      (9 - bitCountN q.m (q.M.getD v.val 0)) := by
  have hd := high_deg_eq_9 h.hdeg β v
  obtain ⟨hl,hc⟩ := low_high_disjoint_cover A
  unfold deg at hd
  have hs := Finset.sum_union hl (f := A (β v).1)
  rw [hc] at hs
  rw [hs, mv_deg_eq h v, sum_over_H β] at hd
  simp_rw [QModel.excess, sub_mul, one_mul, Finset.sum_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  refine sub_le_sub (Finset.sum_le_sum fun i _ => ?_) (by omega)
  simpa only [QModel.incM, ite_mul, one_mul, zero_mul] using (mixed_count_bounds h i v).2

namespace PathTriple

abbrev p : QModel := threeCases[1].model
abbrev x : Fin p.n := ⟨14, by decide⟩
abbrev y : Fin p.n := ⟨20, by decide⟩
abbrev v : Fin p.n := ⟨21, by decide⟩

def E : Finset (Fin p.n) := bitmaskToFinset p.n 63

theorem excess_coeff : ∀ w : Fin p.n,
    p.excess w = (if w = x then 1 else 0) + (if w = y then 1 else 0) +
      (if w = v then 2 else 0) - (if w ∈ E then 1 else 0) := by decide +kernel

theorem excess_sum (f : Fin p.n → ℤ) :
    (∑ w, p.excess w * f w) = f x + f y + 2*f v - ∑ w ∈ E, f w := by
  simp_rw [excess_coeff, sub_mul, add_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← Finset.sum_filter]
  simp

variable {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
    {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def emptyCount (b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) (w : Fin p.n) : ℤ :=
  ∑ z ∈ E, A (b w).1 (b z).1

def demand (w : Fin p.n) : ℤ :=
  (9 - bitCountN p.m (p.M.getD w.val 0)) -
    ∑ i : Fin p.m, (p.hiCap (p.M.getD w.val 0) i.val : ℤ)

theorem demand_le (hr : RealizedQuot p A a b) (w : Fin p.n) :
    demand w + A (b w).1 (b x).1 + A (b w).1 (b y).1 + 2*A (b w).1 (b v).1 ≤
      emptyCount b w := by
  have H := hr.adj_excess w
  rw [excess_sum (fun z => A (b w).1 (b z).1)] at H
  unfold demand emptyCount
  omega

theorem doubles_cover (hr : RealizedQuot p A a b) :
    2 + (∑ z ∈ E, deficit 2 9 A (b v).1 (b z).1) ≤
    deficit 2 9 A (b v).1 (b x).1 + deficit 2 9 A (b v).1 (b y).1 := by
  have hk : ∀ j, (∑ i, p.incK i j) ≤ 2 := by decide +kernel
  have hd : (∑ i, p.baseTheta v i) - p.rho v = 2 := by decide +kernel
  have H := hr.deficit_excess v hk
  rw [hd, excess_sum (fun z => deficit 2 9 A (b v).1 (b z).1), deficit_diag hr.hA] at H
  omega

theorem pair_bound (hr : RealizedQuot p A a b) (w : Fin p.n) (hne : v ≠ w) :
    deficit 2 9 A (b v).1 (b w).1 + emptyCount b v + emptyCount b w ≤
      p.pairCap v w (A (b v).1 (b w).1) + 6 := by
  let j : Fin (rootCells p).length := ⟨0, by decide +kernel⟩
  have heq : bitmaskToFinset p.n ((rootCells p).getD j.val 0) = E := by decide +kernel
  have hl (u : Fin p.n) : ((highCounts (qm := p) b (rootCells p) u).getD j.val 0 : ℤ) =
      emptyCount b u := by
    rw [highCounts_eq_sum hr, heq]; rfl
  have hc : bitCountN p.n ((rootCells p).getD j.val 0) = 6 := by decide +kernel
  have hv : cellHit (rootCells p) j v.val = false := by decide +kernel
  have h := (counts_deficit_interval hr hr.partition v w hne).2
  dsimp only [pairLower] at h
  have H := Finset.single_le_sum (f := fun i : Fin (rootCells p).length => max 0
      (shortened (rootCells p) i (highCounts (qm := p) b (rootCells p) v) w.val (A (b v).1 (b w).1) +
       shortened (rootCells p) i (highCounts (qm := p) b (rootCells p) w) v.val (A (b v).1 (b w).1) -
       room p.n (rootCells p) i v.val w.val))
    (fun _ _ => le_max_left _ _) (Finset.mem_univ j)
  have HP := (le_max_right _ _).trans H
  rw [shortened, shortened, room, hl v, hl w, hc, hv] at HP
  have := hr.hA.binary (b v).1 (b w).1
  cases hw : cellHit (rootCells p) j w.val <;> rw [hw] at HP <;> simp only
    [Bool.false_eq_true, ↓reduceIte] at HP <;> omega


/-- All three special rows are tight in the empty cell. In particular,
neither double-attachment vertex can touch the triple or the other double. -/
theorem forced_rows (hr : RealizedQuot p A a b) :
    emptyCount b v = 4 ∧ emptyCount b x = 3 ∧ emptyCount b y = 3 ∧
    A (b v).1 (b x).1 = 0 ∧ A (b v).1 (b y).1 = 0 ∧ A (b x).1 (b y).1 = 0 ∧
    deficit 2 9 A (b v).1 (b x).1 = 1 ∧ deficit 2 9 A (b v).1 (b y).1 = 1 ∧
    ∀ z ∈ E, deficit 2 9 A (b v).1 (b z).1 = 0 := by
  have H := doubles_cover hr
  have S : 0 ≤ ∑ z ∈ E, deficit 2 9 A (b v).1 (b z).1 :=
    Finset.sum_nonneg (fun _ _ => deficit_nonnegative hr.hA _ _)
  have hv := demand_le hr v
  have hx := demand_le hr x
  have hy := demand_le hr y
  have h₁ := pair_bound hr x (by decide)
  have h₂ := pair_bound hr y (by decide)
  rw [show demand v = 4 by decide +kernel, hr.hA.loopless] at hv
  rw [show demand x = 3 by decide +kernel, hr.hA.loopless, hr.hA.symm (b x).1 (b v).1] at hx
  rw [show demand y = 3 by decide +kernel, hr.hA.loopless, hr.hA.symm (b y).1 (b v).1,
    hr.hA.symm (b y).1 (b x).1] at hy
  have cm (u : Fin p.n) (h : u = x ∨ u = y) :
      bitCountN p.m (p.M.getD v.val 0 &&& p.M.getD u.val 0) = 2 := by
    rcases h with rfl|rfl <;> decide +kernel
  rw [QModel.pairCap, cm x (Or.inl rfl)] at h₁
  rw [QModel.pairCap, cm y (Or.inr rfl)] at h₂
  have vx := hr.hA.binary (b v).1 (b x).1
  have vy := hr.hA.binary (b v).1 (b y).1
  have xy := hr.hA.binary (b x).1 (b y).1
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try omega
  intro z hz
  have hl := Finset.single_le_sum (f := fun z => deficit 2 9 A (b v).1 (b z).1)
    (fun _ _ => deficit_nonnegative hr.hA _ _) hz
  have hn := deficit_nonnegative hr.hA (b v).1 (b z).1
  omega

end PathTriple
end LeapsInBounds.Proofs.BookRamseyDefectQuotient

