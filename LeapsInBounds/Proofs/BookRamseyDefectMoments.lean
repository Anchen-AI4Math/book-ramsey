module
public import LeapsInBounds.Proofs.BookRamseyDefectFour
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {q : QModel} {A : Fin 25 → Fin 25 → ℤ}
    {a : Fin q.m ≃ {u // u ∈ lowVertices A}}
    {b : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def QModel.highDegree (q : QModel) (x : Fin q.n) : ℤ :=
  9 - bitCountN q.m (q.M.getD x.val 0)

def joint (r : Fin q.n → Fin q.n → ℤ) (x y) := ∑ z, r x z * r y z

theorem RealizedQuot.highDegree (hr : RealizedQuot q A a b) (x : Fin q.n) :
    (∑ z, A (b x).1 (b z).1) = q.highDegree x := by
  have hd := high_deg_eq_9 hr.hdeg b x
  obtain ⟨hl,hc⟩ := low_high_disjoint_cover A
  unfold deg at hd
  have hs := Finset.sum_union hl (f := A (b x).1)
  rw [hc] at hs
  rw [hs,mv_deg_eq hr x,sum_over_H b] at hd
  unfold QModel.highDegree
  omega

theorem RealizedQuot.highPair (hr : RealizedQuot q A a b) (i j : Fin q.n) (hne : i ≠ j) :
    joint (q := q) (fun z w => A (b z).1 (b w).1) i j + 2*A (b i).1 (b j).1 +
      deficit 2 9 A (b i).1 (b j).1 =
      4 - bitCountN q.m (q.M.getD i.val 0 &&& q.M.getD j.val 0) := by
  obtain ⟨hd,hc⟩ := low_high_disjoint_cover A
  have hl : (∑ t ∈ lowVertices A, A t (b i).1 * A t (b j).1) =
      (bitCountN q.m (q.M.getD i.val 0 &&& q.M.getD j.val 0) : ℤ) := by
    rw [sum_over_L a, bitCountN_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hr.hM_spec t i, hr.hM_spec t j, Nat.testBit_and]
    cases (q.M.getD i.val 0).testBit t.val <;>
      cases (q.M.getD j.val 0).testBit t.val <;> simp
  have H := high_pair_deficit_formula hr.hA hd hc
    (fun he => hne (b.injective (Subtype.ext he))) (high_deg_eq_9 hr.hdeg b i)
    (high_deg_eq_9 hr.hdeg b j)
  rw [hl, sum_over_H b] at H
  dsimp only [joint] at H ⊢
  omega



/-- Integer tangent to the second moment. With k = 1 and t between zero
and three, the residual counts exactly twice the two extreme events. -/
def residual (k t : ℤ) := (t-k)*(t-k-1)

theorem residual_nn (k t : ℤ) : 0 ≤ residual k t := by
  unfold residual
  by_cases h : k < t
  · exact mul_nonneg (by omega) (by omega)
  exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

def QModel.budget (q : QModel) (r : Fin q.n → Fin q.n → ℤ)
    (x y : Fin q.n) := if x = y then q.highDegree x else q.pairCap x y (r x y)

/-- A cell may be split into any chosen singleton witnesses, or omitted.
The nonnegative residual on unobserved vertices is simply dropped. -/
theorem RealizedQuot.multirow (hr : RealizedQuot q A a b)
    (k : ℤ) (U W : Finset (Fin q.n)) :
    let r := fun x y => A (b x).1 (b y).1
    (∑ z ∈ W, residual k (∑ x ∈ U, r x z)) ≤
      (∑ x ∈ U, ∑ y ∈ U, q.budget r x y) -
        (2*k+1)*(∑ x ∈ U, q.highDegree x) + q.n * (k*(k+1)) := by
  intro r
  have pair (x y) : (∑ z, r x z * r y z) ≤ q.budget r x y := by
    by_cases he : x = y
    · subst y
      rw [QModel.budget,if_pos rfl,← hr.highDegree]
      refine Finset.sum_le_sum fun z _ => ?_
      unfold r
      rcases hr.hA.binary (b x).1 (b z).1 with hz|hz <;> rw [hz] <;> decide
    rw [QModel.budget,if_neg he,QModel.pairCap]
    have H := hr.highPair x y he
    have := deficit_nonnegative hr.hA (b x).1 (b y).1
    dsimp only [joint] at H
    unfold r
    omega
  have upper := Finset.sum_le_sum (s := U) (fun x _ =>
    Finset.sum_le_sum (s := U) (fun y _ => pair x y))
  let f := fun z => ∑ x ∈ U, r x z
  have sq : (∑ z, f z * f z) = ∑ x ∈ U, ∑ y ∈ U, ∑ z, r x z * r y z := by
    unfold f
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have mass : (∑ z, f z) = ∑ x ∈ U, q.highDegree x := by
    unfold f
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => hr.highDegree x
  have expand (t) : residual k t = t*t - (2*k+1)*t + k*(k+1) := by
    unfold residual
    ring
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W)
    (fun _ _ _ => residual_nn _ _)) ?_
  change (∑ z, residual k (f z)) ≤ _
  simp only [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sq,mass]
  exact add_le_add (sub_le_sub upper le_rfl) (le_of_eq (by ring))

end LeapsInBounds.Proofs.BookRamseyDefectQuotient
