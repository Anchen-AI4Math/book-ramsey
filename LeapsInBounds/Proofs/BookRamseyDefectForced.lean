module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaForkJoin
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {q : QModel} {A : Fin 25 → Fin 25 → ℤ}
  {α : Fin q.m ≃ {u // u ∈ lowVertices A}}
  {β : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}



def QModel.hitFee (q : QModel) (p : Fin q.m → ℤ) (v u w : Fin q.n) :=
  if w = v ∨ w = u then q.score p 1 w else overlapFee (q.score p 1 w) (q.score p 1 w)

/-- At a red pair each endpoint contributes just one weighted incidence.
All other terms use the two-point overlap fee. -/
theorem RealizedQuot.red_cost (h : RealizedQuot q A α β)
    (p : Fin q.m → ℤ) (hp : ∀ i, 0 ≤ p i) (v u : Fin q.n)
    (edge : A (β v).1 (β u).1 = 1) :
    q.gain p 1 v + q.gain p 1 u ≤
    (∑ w, q.hitFee p v u w) + (2 - ∑ i, q.incM v i * q.incM u i) := by
  have row (j : Fin q.n) : q.gain p 1 j ≤ (∑ w, q.score p 1 w * A (β j).1 (β w).1) := by
    rw [h.score_eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hp i) (deficit_nonnegative h.hA _ _))
  obtain ⟨hd,hc⟩ := low_high_disjoint_cover A
  have H := high_pair_deficit_formula h.hA hd hc
    (red_ne h.hA edge) (high_deg_eq_9 h.hdeg β v) (high_deg_eq_9 h.hdeg β u)
  rw [sum_over_L α,sum_over_H β] at H
  simp_rw [h.hM_spec] at H
  have hs : (∑ w, q.score p 1 w * A (β v).1 (β w).1) +
      (∑ w, q.score p 1 w * A (β u).1 (β w).1) -
      (∑ w, A (β v).1 (β w).1 * A (β u).1 (β w).1) ≤
      ∑ w, q.hitFee p v u w := by
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    unfold QModel.hitFee
    split
    · rename_i hw
      rcases hw with h0|h0 <;> rw [h0] <;> simp [h.hA.loopless,h.hA.symm (β u).1 (β v).1,edge]
    · unfold overlapFee
      rcases h.hA.binary (β v).1 (β w).1 with hv|hv <;>
        rcases h.hA.binary (β u).1 (β w).1 with hu|hu <;>
        rw [hv,hu] <;> simp only [mul_zero, mul_one] <;> omega
  change deficit 2 9 A (β v).1 (β u).1 =
    4 - 2 * A (β v).1 (β u).1 - (∑ i, q.incM v i * q.incM u i) -
    (∑ w, A (β v).1 (β w).1 * A (β u).1 (β w).1) at H
  have hv := row v
  have hu := row u
  have nn := deficit_nonnegative h.hA (β v).1 (β u).1
  omega

namespace Five
def cutWeight (s : ℕ) (i : Fin 5) : ℤ := if s.testBit i.val then 1 else 0
abbrev Block := Fin 20 × Fin 20 × ℕ
def bans : List (List Block) := [
  [(4,16,19),(4,17,18),(7,11,13),(7,13,12),(11,13,12),(16,17,18)],
  [(7,8,6),(7,17,23),(8,17,23),(10,11,9),(10,16,27),(11,16,27),(12,13,12),(16,17,19)],
  [(5,16,19),(5,17,19),(7,8,6),(10,11,9),(12,13,12),(16,17,19)],
  [(4,17,19),(4,18,19),(7,8,6),(7,19,30),(8,19,30),(11,12,9),(11,19,29),(12,19,29),(13,19,12),(17,18,19)],
  [(3,18,22),(4,18,22),(5,8,23),(5,17,19),(5,18,7),(8,18,6),(10,11,9),(12,13,12),(12,18,30),(13,18,30),(17,18,19),(18,19,23)],
  [(8,12,15),(8,13,14),(8,17,23),(8,18,22),(12,13,13),(12,17,27),(17,18,19)]]

def cutTest (c : Design) (z : Block) :=
  let q := c.model
  let p := cutWeight z.2.2
  let v := z.1
  let u := z.2.1
  decide ((∑ w, q.hitFee p v u w) + (2 - ∑ i, q.incM v i * q.incM u i) <
    q.gain p 1 v + q.gain p 1 u)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem bans_ok : ∀ i : Fin 6, (bans.getD i.val []).all (cutTest (six.getD i.val designs[0])) = true := by
  decide +kernel

theorem bans_count : bans.flatten.length = 49 := by decide +kernel

theorem missing (i : Fin 6) (z : Block) (hz : z ∈ bans.getD i.val [])
    {a : Fin 5 ≃ {u // u ∈ lowVertices A}}
    {b : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A}}
    (hr : RealizedQuot (six.getD i.val designs[0]).model A a b) :
    A (b z.1).1 (b z.2.1).1 = 0 := by
  have H := List.all_eq_true.mp (bans_ok i) z hz
  apply (hr.hA.binary _ _).resolve_right
  intro edge
  have le := hr.red_cost (cutWeight z.2.2) (by intro l;unfold cutWeight; split <;> decide)
    z.1 z.2.1 edge
  exact (not_lt_of_ge le) (of_decide_eq_true H)
end Five
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
