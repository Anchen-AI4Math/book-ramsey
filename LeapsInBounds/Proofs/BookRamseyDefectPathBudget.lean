module
public import LeapsInBounds.Proofs.BookRamseyDefectPathReflect

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def d (b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}) (x y : V) :=
  deficit 2 9 A (b x).1 (b y).1

/- W consists of the seven unattached vertices and the two vertices
attached only to the centre. X and Y each consist of six vertices
attached to a single leaf, possibly together with the centre. -/
def W : Finset V := Refine.fibre label 0 ∪ Refine.fibre label 1
def X : Finset V := Refine.fibre label 2 ∪ Refine.fibre label 3
def Y : Finset V := Refine.fibre label 4 ∪ Refine.fibre label 5

theorem parts (f : V → ℤ) :
    (∑ w ∈ W, f w) + (∑ w ∈ col l, f w) + (∑ w ∈ col r, f w) = (∑ w, f w) + f v ∧
    (∑ w ∈ X, f w) = (∑ w ∈ col l, f w) - f v ∧
    (∑ w ∈ Y, f w) = (∑ w ∈ col r, f w) - f v := by
  have H := split f
  rw [W,X,Y,Finset.sum_union (by decide +kernel),Finset.sum_union (by decide +kernel),
    Finset.sum_union (by decide +kernel)]
  change ct f 0 + ct f 1 + _ + _ = _ ∧ ct f 2 + ct f 3 = _ ∧ ct f 4 + ct f 5 = _
  omega

theorem col_as_sum (f : V → ℤ) (i : I) :
    (∑ w ∈ col i, f w) = ∑ w, p.incM w i * f w := by
  rw [col,Finset.sum_filter]
  simp only [label,QModel.incM,ite_mul,one_mul,zero_mul]
  rfl

variable (h : RealizedQuot p A a b)
include h

theorem budget (x : V) : (∑ w, d b x w) = 3 + 2*mass x - μ a b x := by
  have H := quotient_row_budget h x
  rw [Fin.sum_univ_def] at H
  change (∑ w, d b x w) = 3 + 2*mass x -
    (μ a b x + (deficit 2 9 A (a l).1 (b x).1 + (deficit 2 9 A (a r).1 (b x).1 + 0))) at H
  rw [leaf_zero h l (by decide),leaf_zero h r (by decide),add_zero,add_zero,add_zero] at H
  exact H

theorem leaf_column (x : V) (i : I) (hi : i ≠ c) :
    (∑ w ∈ col i, d b x w) = mass x + 1 - μ a b x := by
  have eq : p.baseTheta x i = mass x + 1 ∧ p.rem i.val = 0 :=
    (show ∀ x : V, ∀ i : I, i ≠ c →
      p.baseTheta x i = mass x + 1 ∧ p.rem i.val = 0 by decide +kernel) x i hi
  have he : (∑ j, p.incK i j * deficit 2 9 A (a j).1 (b x).1) = μ a b x := by
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
    · rw [(show ∀ j : I, j ≠ c → p.incK j c = 1 by decide +kernel) i hi,one_mul]; rfl
    intro j _ hj
    rw [leaf_zero h j hj,mul_zero]
  have H := quotient_column_bounds h x i
  dsimp only at H
  rw [eq.1,he,leaf_zero h i hi,eq.2] at H
  simp only [Nat.cast_zero,add_zero,sub_zero] at H
  rw [col_as_sum]
  exact le_antisymm H.2 H.1

theorem centre_column (x : V) :
    (∑ w ∈ col c, d b x w) = mass x + μ a b x + ∑ w, row b x w * μ a b w := by
  obtain ⟨hd,hc⟩ := low_high_disjoint_cover A
  have H := commutator_column_sum_eq h.hA h.hdeg hd hc rfl (a c).2 (b x).2
  rw [mv_deg_eq h x,k_deg_eq h c,sum_over_L a,sum_over_L a,sum_over_H b,sum_over_H b] at H
  have low (i : I) : deficit 2 9 A (a c).1 (a i).1 = 0 := by
    rw [← qEntry_eq_deficit h, (show ∀ i : I, p.qEntry c.val i.val = 0 by decide +kernel) i]
    rfl
  have kn (i : I) : A (a c).1 (a i).1 * deficit 2 9 A (a i).1 (b x).1 = 0 := by
    by_cases hi : i = c
    · subst i; rw [h.hA.loopless,zero_mul]
    rw [leaf_zero h i hi,mul_zero]
  simp only [kn,low,mul_zero,Finset.sum_const_zero,add_zero,sub_zero,
    show bitCountN p.m (p.K.getD c.val 0) = 2 by decide +kernel,
    Nat.cast_ofNat,sub_add_cancel,h.hM_spec] at H
  rw [col_as_sum]
  exact H

theorem blocks (x : V) :
    (∑ w ∈ W, d b x w) = 1 + μ a b x + d b x v ∧
    (∑ w ∈ X, d b x w) = mass x + 1 - μ a b x - d b x v ∧
    (∑ w ∈ Y, d b x w) = mass x + 1 - μ a b x - d b x v ∧
    (∑ w ∈ W, row b x w) = 3 + p.incM x c + row b x v := by
  have hd := parts (d b x)
  rw [leaf_column h x l (by decide),leaf_column h x r (by decide),budget h] at hd
  have ha := (parts (row b x)).1
  rw [mixed h x l,mixed h x r,if_neg (show l ≠ c by decide),if_neg (show r ≠ c by decide),
    deg_row h] at ha
  have eq := (show ∀ x : V, cap x l + cap x r + mass x + p.incM x c = 6
    by decide +kernel) x
  omega

omit h in
theorem marked_column {t : Choice} (ht : t ∈ twelve) (hr : Reduced a b t) (x : V) :
    (∑ w ∈ col c, d b x w) = mass x + μ a b x + row b x t.2.1 + row b x t.2.2 := by
  have he (w) : μ a b w = (if w = t.2.1 then 1 else 0) + (if w = t.2.2 then 1 else 0) := by
    rw [hr.2.2]
    by_cases hw : w = t.2.1
    · subst w; simp [distinct t ht]
    simp [hw]
  rw [centre_column hr.1 x]
  simp only [he, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_assoc]

theorem empty_neighbours (x : V) :
    ct (row b x) 0 = mass x + p.incM x c + μ a b x +
      ct (row b x) 3 + ct (row b x) 5 + row b x v := by
  have H := split (row b x)
  rw [deg_row h, mixed h x l, mixed h x r, mixed h x c,
    if_neg (show l ≠ c by decide), if_neg (show r ≠ c by decide), if_pos rfl] at H
  have eq := (show ∀ x : V, cap x l + cap x r + cap x c + 2 * mass x + p.incM x c = 9
    by decide +kernel) x
  omega

theorem pair (x y : V) (hne : x ≠ y) :
    (∑ w, row b x w * row b y w) + 2*row b x y + d b x y =
      4 - bitCountN p.m (label x &&& label y) := by
  obtain ⟨hd,hc⟩ := low_high_disjoint_cover A
  have hl : (∑ t ∈ lowVertices A, A t (b x).1 * A t (b y).1) =
      (bitCountN p.m (label x &&& label y) : ℤ) := by
    rw [sum_over_L a, bitCountN_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [h.hM_spec t x, h.hM_spec t y, Nat.testBit_and]
    unfold label
    cases (p.M.getD x.val 0).testBit t.val <;>
      cases (p.M.getD y.val 0).testBit t.val <;> simp
  have H := high_pair_deficit_formula h.hA hd hc
    (fun he => hne (b.injective (Subtype.ext he))) (high_deg_eq_9 h.hdeg b x)
    (high_deg_eq_9 h.hdeg b y)
  rw [hl, sum_over_H b] at H
  dsimp only [row,d,V] at H ⊢
  omega

#print axioms empty_neighbours
#print axioms pair
#print axioms blocks
#print axioms marked_column
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
