module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaOdd
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {q : QModel} {A : Fin 25 → Fin 25 → ℤ}
  {α : Fin q.m ≃ {u // u ∈ lowVertices A}}
  {β : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}


def QModel.gain (q : QModel) (p : Fin q.m → ℤ) (k : ℤ) (v : Fin q.n) :=
  k * (9 - (bitCountN q.m (q.M.getD v.val 0) : ℤ)) -
    ∑ i, p i * (q.hiCap (q.M.getD v.val 0) i.val : ℤ)

def QModel.score (q : QModel) (p : Fin q.m → ℤ) (k : ℤ) (w : Fin q.n) :=
  k - ∑ i, p i * q.incM w i

theorem RealizedQuot.score_eq (h : RealizedQuot q A α β)
    (p : Fin q.m → ℤ) (k : ℤ) (v : Fin q.n) :
    (∑ w, q.score p k w * A (β v).1 (β w).1) =
      q.gain p k v + ∑ i, p i * deficit 2 9 A (α i).1 (β v).1 := by
  have hd := high_deg_eq_9 h.hdeg β v
  obtain ⟨hl,hc⟩ := low_high_disjoint_cover A
  unfold deg at hd
  have hs := Finset.sum_union hl (f := A (β v).1)
  rw [hc] at hs
  rw [hs, mv_deg_eq h v, sum_over_H β] at hd
  have hh : (∑ w, A (β v).1 (β w).1) =
      9 - (bitCountN q.m (q.M.getD v.val 0) : ℤ) := by omega
  unfold QModel.score QModel.gain
  simp_rw [sub_mul,Finset.sum_mul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hh,Finset.sum_comm]
  simp_rw [mix_eq_hiCap_sub h, mul_sub, Finset.mul_sum]
  rw [Finset.sum_sub_distrib]
  simp only [QModel.incM, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  omega

def overlapFee (r s : ℤ) := max 0 (max r (max s (r+s-1)))

theorem RealizedQuot.overlap_cut (h : RealizedQuot q A α β)
    (p t : Fin q.m → ℤ) (k l : ℤ) (v u : Fin q.n) (hne : v ≠ u) :
    q.gain p k v + (∑ i, p i * deficit 2 9 A (α i).1 (β v).1) +
    (q.gain t l u + ∑ i, t i * deficit 2 9 A (α i).1 (β u).1) +
    deficit 2 9 A (β v).1 (β u).1 ≤
    (∑ w, overlapFee (q.score p k w) (q.score t l w)) +
    (4 - ∑ i, q.incM v i * q.incM u i) := by
  obtain ⟨hd,hc⟩ := low_high_disjoint_cover A
  have H := high_pair_deficit_formula h.hA hd hc
    (fun he => hne (β.injective (Subtype.ext he))) (high_deg_eq_9 h.hdeg β v)
      (high_deg_eq_9 h.hdeg β u)
  rw [sum_over_L α,sum_over_H β] at H
  simp_rw [h.hM_spec] at H
  rw [← h.score_eq,← h.score_eq]
  have hs : (∑ w, q.score p k w * A (β v).1 (β w).1) +
      (∑ w, q.score t l w * A (β u).1 (β w).1) -
      (∑ w, A (β v).1 (β w).1 * A (β u).1 (β w).1) ≤
      ∑ w, overlapFee (q.score p k w) (q.score t l w) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    unfold overlapFee
    rcases h.hA.binary (β v).1 (β w).1 with hv|hv <;>
      rcases h.hA.binary (β u).1 (β w).1 with hu|hu <;>
      rw [hv,hu] <;> simp only [mul_zero, mul_one] <;> omega
  change deficit 2 9 A (β v).1 (β u).1 =
    4 - 2 * A (β v).1 (β u).1 - (∑ i, q.incM v i * q.incM u i) -
    (∑ w, A (β v).1 (β w).1 * A (β u).1 (β w).1) at H
  have := h.hA.binary (β v).1 (β u).1
  omega

theorem RealizedQuot.tight_cut (h : RealizedQuot q A α β)
    (v u : Fin q.n) (t : Fin q.m → ℤ) (k : ℤ)
    (hμ : ∀ i, deficit 2 9 A (α i).1 (β v).1 = 0)
    (hz : deficit 2 9 A (β v).1 (β u).1 = 0)
    (hp : ∀ i, 0 ≤ t i)
    (hb : ∀ w, w ≠ v → w ≠ u → (∑ i, t i * q.incM w i) ≤ k) :
    (∑ i, t i * q.baseTheta v i) ≤ k * q.rho v := by
  have H (i : Fin q.m) := (quotient_column_bounds h v i).1
  simp only [hμ, mul_zero,Finset.sum_const_zero,add_zero,sub_zero] at H
  have HH := quotient_row_budget h v
  simp only [hμ,Finset.sum_const_zero,sub_zero] at HH
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (H i) (hp i)).trans ?_
  rw [← HH]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w _
  by_cases hv : w = v
  · subst w; simp [deficit_diag h.hA]
  by_cases hu : w = u
  · subst w; simp [hz]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hb w hv hu) (deficit_nonnegative h.hA _ _)

namespace Five.Twin
abbrev p : QModel := designs[33].model
abbrev x : Fin p.n := ⟨18,by decide⟩
abbrev y : Fin p.n := ⟨19,by decide⟩
def r (i : Fin p.m) : ℤ := if i.val = 2 ∨ i.val = 3 then 1 else 2
def t (i : Fin p.m) : ℤ := if i.val = 4 then 2 else 1
set_option maxHeartbeats 4000000
theorem weights :
    (∑ w, overlapFee (p.score r 2 w) (p.score r 2 w)) +
      (4 - ∑ i, p.incM x i * p.incM y i) = p.gain r 2 x + p.gain r 2 y ∧
    (∀ i, 1 ≤ r i) ∧ (∀ i, 0 ≤ t i) ∧
    (∀ w, w ≠ x → w ≠ y → (∑ i, t i * p.incM w i) ≤ 2) ∧
    2 * p.rho x < (∑ i, t i * p.baseTheta x i) := by decide +kernel

theorem exclude : ¬ Occurs A designs[33] := by
  rintro ⟨a,b,h,_⟩
  change RealizedQuot p A a b at h
  obtain ⟨hw,hr,ht,hb,hlt⟩ := weights
  have H := h.overlap_cut r r 2 2 x y (by decide)
  rw [hw] at H
  have nn (w : Fin p.n) (i : Fin p.m) : 0 ≤ r i * deficit 2 9 A (a i).1 (b w).1 :=
    mul_nonneg (by have := hr i; omega) (deficit_nonnegative h.hA _ _)
  have nx := Finset.sum_nonneg (s := Finset.univ) fun i _ => nn x i
  have ny := Finset.sum_nonneg (s := Finset.univ) fun i _ => nn y i
  have nz := deficit_nonnegative h.hA (b x).1 (b y).1
  have hz : deficit 2 9 A (b x).1 (b y).1 = 0 := by omega
  have hμ (i : Fin p.m) : deficit 2 9 A (a i).1 (b x).1 = 0 := by
    have le := Finset.single_le_sum (f := fun j => r j * deficit 2 9 A (a j).1 (b x).1)
      (fun j _ => nn x j) (Finset.mem_univ i)
    have n := deficit_nonnegative h.hA (a i).1 (b x).1
    have lh := mul_le_mul_of_nonneg_right (hr i) n
    rw [one_mul] at lh
    omega
  exact not_lt_of_ge (h.tight_cut x y t 2 hμ hz ht hb) hlt

end Five.Twin

namespace Five
def eight : List Design :=
  [designs[0], designs[16], designs[18], designs[26], designs[27], designs[29],
   designs[31], designs[36]]

theorem cover_110_eight (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 110) : ∃ c ∈ eight, Occurs A c := by
  obtain ⟨c,hc,occ⟩ := cover_110_nine h d edges
  have sub : c = designs[33] ∨ c ∈ eight := by
    simp only [nine,eight,List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    tauto
  exact ⟨c,sub.resolve_left (by rintro rfl; exact Twin.exclude occ),occ⟩
#print axioms Twin.exclude
#print axioms cover_110_eight
end Five
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
