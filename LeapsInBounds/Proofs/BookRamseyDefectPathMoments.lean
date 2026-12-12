module
public import LeapsInBounds.Proofs.BookRamseyDefectPathSplit

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/- The exact pair-capacity sum bounds the second moments of all columns.
Round the average column sum separately in the two small attachment
classes. This allows rejection before their individual edges are known. -/
def E := Refine.fibre label 0
def B := Refine.fibre label 1

def squareSum {α β : Type} (R : α → β → ℤ) (S : Finset α) (T : Finset β) :=
  ∑ w ∈ T, (∑ x ∈ S, R x w)^2

def floorBound (k n z : ℤ) := (2*k+1)*z - k*(k+1)*n

theorem integer_square (k z : ℤ) : (2*k+1)*z - k*(k+1) ≤ z^2 := by
  have H : 0 ≤ (z-k)*(z-k-1) := by
    by_cases h : z ≤ k
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith only [H]

theorem moment_lower {α β : Type} (R : α → β → ℤ) (S : Finset α) (T : Finset β)
    (k : ℤ) :
    floorBound k T.card (∑ x ∈ S, ∑ w ∈ T, R x w) ≤ squareSum R S T := by
  have H := Finset.sum_le_sum (s := T) (fun w _ => integer_square k (∑ x ∈ S, R x w))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum, Finset.sum_const,nsmul_eq_mul,
    mul_comm (T.card : ℤ),Finset.sum_comm] at H
  exact H

theorem square_as_pairs {α β : Type} (R : α → β → ℤ) (S : Finset α) (T : Finset β) :
    squareSum R S T = ∑ x ∈ S, ∑ y ∈ S, ∑ w ∈ T, R x w * R y w := by
  unfold squareSum
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def allowance (b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}) (x y : V) : ℤ :=
  if x = y then 9 - mass x else 4 - bitCountN p.m (label x &&& label y) - 2 * row b x y

def onE (b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}) (a : I ≃ {u // u ∈ lowVertices A})
    (x : V) := mass x + p.incM x c + μ a b x + ct (row b x) 3 + ct (row b x) 5 + row b x v

def onB (b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}) (a : I ≃ {u // u ∈ lowVertices A})
    (x : V) := 3 + p.incM x c + row b x v - onE b a x

variable (h : RealizedQuot p A a b)
include h

theorem moment_exact (S : Finset V) :
    squareSum (row b) S Finset.univ = ∑ x ∈ S, ∑ y ∈ S, (allowance b x y - d b x y) := by
  rw [square_as_pairs]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold allowance
  split
  next he =>
    subst y
    rw [← deg_row h,show d b x x = 0 from deficit_diag h.hA _,sub_zero]
    refine Finset.sum_congr rfl fun w _ => ?_
    have : row b x w = 0 ∨ row b x w = 1 := h.hA.binary _ _
    rcases this with e|e <;> rw [e] <;> decide
  next he =>
    have H := pair h x y he
    omega

theorem moment_E (S : Finset V) (k : ℤ) :
    floorBound k 7 (∑ x ∈ S, onE b a x) ≤ squareSum (row b) S E := by
  have H := moment_lower (row b) S E k
  have he (x : V) : (∑ w ∈ E, row b x w) = onE b a x := empty_neighbours h x
  simp_rw [he,show E.card = 7 by decide +kernel] at H
  exact H

theorem moment_B (S : Finset V) (k : ℤ) :
    floorBound k 2 (∑ x ∈ S, onB b a x) ≤ squareSum (row b) S B := by
  have H := moment_lower (row b) S B k
  have he (x : V) : (∑ w ∈ B, row b x w) = onB b a x := by
    have hs := (blocks h x).2.2.2
    rw [W, Finset.sum_union (by decide +kernel)] at hs
    have he : (∑ w ∈ E, row b x w) = onE b a x := empty_neighbours h x
    unfold E at he
    rw [he] at hs
    exact eq_sub_of_add_eq' hs
  simp_rw [he,show B.card = 2 by decide +kernel] at H
  exact H

/- Include all deficits internal to S in the cut. -/
theorem cross_budget (S : Finset V) (k j : ℤ) :
    squareSum (row b) S (Finset.univ \ W) +
    floorBound k 7 (∑ x ∈ S, onE b a x) + floorBound j 2 (∑ x ∈ S, onB b a x) ≤
    ∑ x ∈ S, ∑ y ∈ S, (allowance b x y - d b x y) := by
  have he := moment_E h S k
  have hb := moment_B h S j
  have hu := moment_exact h S
  have hs := Finset.sum_sdiff (f := fun w => (∑ x ∈ S, row b x w)^2) (Finset.subset_univ W)
  have hw : W = E ∪ B := rfl
  have H : squareSum (row b) S W = squareSum (row b) S E + squareSum (row b) S B := by
    unfold squareSum
    rw [hw,Finset.sum_union (by decide +kernel)]
  change squareSum (row b) S (Finset.univ \ W) + squareSum (row b) S W =
    squareSum (row b) S Finset.univ at hs
  omega

theorem exterior_budget (S : Finset V) (k : ℤ) :
    squareSum (row b) S (Finset.univ \ E) + floorBound k 7 (∑ x ∈ S, onE b a x) ≤
    ∑ x ∈ S, ∑ y ∈ S, (allowance b x y - d b x y) := by
  have he := moment_E h S k
  have hu := moment_exact h S
  have hs := Finset.sum_sdiff (f := fun w => (∑ x ∈ S, row b x w)^2) (Finset.subset_univ E)
  change squareSum (row b) S (Finset.univ \ E) + squareSum (row b) S E =
    squareSum (row b) S Finset.univ at hs
  omega

/-- When S is disjoint from W, both sides are determined by
the 13 by 13 induced graph off W, the attachment masks and the marks. -/
theorem cross_cut (S : Finset V) (k j : ℤ) :
    squareSum (row b) S (Finset.univ \ W) +
    floorBound k 7 (∑ x ∈ S, onE b a x) + floorBound j 2 (∑ x ∈ S, onB b a x) ≤
    ∑ x ∈ S, ∑ y ∈ S, allowance b x y := by
  apply (cross_budget h S k j).trans
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    sub_le_self _ (deficit_nonnegative h.hA _ _)

theorem exterior_cut (S : Finset V) (k : ℤ) :
    squareSum (row b) S (Finset.univ \ E) + floorBound k 7 (∑ x ∈ S, onE b a x) ≤
    ∑ x ∈ S, ∑ y ∈ S, allowance b x y := by
  apply (exterior_budget h S k).trans
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    sub_le_self _ (deficit_nonnegative h.hA _ _)

#print axioms cross_budget
#print axioms exterior_budget
#print axioms cross_cut
#print axioms exterior_cut
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
