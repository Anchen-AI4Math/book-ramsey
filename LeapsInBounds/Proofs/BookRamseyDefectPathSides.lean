module
public import LeapsInBounds.Proofs.BookRamseyDefectPathBudget

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def side (i : I) := (col i).erase v
theorem side_l : side l = X := by decide +kernel
theorem side_r : side r = Y := by decide +kernel
theorem side_facts : ∀ i : I, i ≠ c →
    (side i).card = 6 ∧ v ∈ col i ∧ (∑ w ∈ side i, p.incM w c) = 2 ∧
    ∀ x ∈ side i, cap x i = 2 - p.incM x c ∧ mass x = 1 + p.incM x c ∧
      ∀ y ∈ side i, 1 ≤ bitCountN p.m (label x &&& label y) := by decide +kernel

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def inside (b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}) (i : I) (x : V) :=
  ∑ w ∈ side i, row b x w

variable (h : RealizedQuot p A a b)
include h

theorem side_degree {i : I} (hi : i ≠ c) {x} (hx : x ∈ side i) :
    inside b i x = 2 - p.incM x c - row b x v := by
  obtain ⟨_,hv,_,hf⟩ := side_facts i hi
  have H := Finset.sum_erase_add _ (row b x) hv
  rw [mixed h x i, if_neg hi, sub_zero,(hf x hx).1] at H
  exact eq_sub_of_add_eq H

theorem across_degree {i j : I} (hi : i ≠ c) (hj : j ≠ c) (he : i ≠ j)
    {x} (hx : x ∈ side i) : inside b j x = inside b i x + 1 := by
  have H := Finset.sum_erase_add _ (row b x) (side_facts j hj).2.1
  have heq : cap x j = 3 - p.incM x c :=
    (show ∀ i j : I, i ≠ c → j ≠ c → i ≠ j → ∀ x ∈ side i, cap x j = 3 - p.incM x c
      by decide +kernel) i j hi hj he x hx
  rw [mixed h x j,if_neg hj,sub_zero,heq] at H
  change inside b j x + _ = _ at H
  rw [side_degree h hi hx]
  omega

theorem side_total {i : I} (hi : i ≠ c) : (∑ x ∈ side i, inside b i x) = 8 := by
  obtain ⟨hc,hv,he,_⟩ := side_facts i hi
  have H : (∑ x ∈ side i, row b x v) = 2 := by
    have H := Finset.sum_erase_add _ (row b v) hv
    have hk := (show ∀ i : I, i ≠ c → cap v i = 2 by decide +kernel) i hi
    rw [mixed h v i, if_neg hi,sub_zero,hk,show row b v v = 0 from h.hA.loopless _,add_zero] at H
    exact (Finset.sum_congr rfl fun x _ => h.hA.symm (b x).1 (b v).1).trans H
  rw [Finset.sum_congr rfl (fun x hx => side_degree h hi hx),
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, he,H,Finset.sum_const,hc]
  decide

private theorem nn (x y : V) : 0 ≤ row b x y := by
  have : row b x y = 0 ∨ row b x y = 1 := h.hA.binary _ _
  omega

private theorem triangle_external {i : I} (hi : i ≠ c) {x y z : V}
    (hx : x ∈ side i) (hy : y ∈ side i) (hz : z ∈ side i)
    (hxy : row b x y = 1) (hxz : row b x z = 1) (hyz : row b y z = 1) :
    (∑ w ∈ Finset.univ \ side i, row b x w) = 6 := by
  have hn : y ≠ z := by
    intro e; subst z
    have : row b y y = 0 := h.hA.loopless _
    omega
  have H := Finset.sum_le_sum_of_subset_of_nonneg (f := row b x)
    (show ({y,z} : Finset V) ⊆ side i from Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz))
    (fun w _ _ => nn h x w)
  rw [Finset.sum_insert (by simp [hn]),Finset.sum_singleton,hxy,hxz] at H
  change 1 + 1 ≤ inside b i x at H
  have hs := side_degree h hi hx
  have hm := ((side_facts i hi).2.2.2 x hx).2.1
  have hn0 : 0 ≤ p.incM x c := by unfold QModel.incM; split <;> decide
  have hn1 := nn h x v
  have hd := Finset.sum_sdiff (f := row b x) (Finset.subset_univ (side i))
  rw [deg_row h] at hd
  change _ + inside b i x = _ at hd
  omega

private theorem triangle_blank {i : I} (hi : i ≠ c) {x y z : V}
    (hx : x ∈ side i) (hy : y ∈ side i) (hz : z ∈ side i)
    (hxy : row b x y = 1) (hxz : row b x z = 1) (hyz : row b y z = 1) :
    (∑ w ∈ Finset.univ \ side i, row b x w * row b y w) = 0 := by
  have hn : x ≠ y := by
    intro e; subst y
    have : row b x x = 0 := h.hA.loopless _
    omega
  have hp := pair h x y hn
  have hn0 : 0 ≤ d b x y := deficit_nonnegative h.hA _ _
  have hn1 := ((side_facts i hi).2.2.2 x hx).2.2 y hy
  have hn2 (w) : 0 ≤ row b x w * row b y w := mul_nonneg (nn h _ _) (nn h _ _)
  have hs := Finset.single_le_sum (f := fun w => row b x w * row b y w) (fun w _ => hn2 w) hz
  rw [hxz,hyz] at hs
  have hd := Finset.sum_sdiff (f := fun w => row b x w * row b y w) (Finset.subset_univ (side i))
  have hf : 0 ≤ ∑ w ∈ Finset.univ \ side i, row b x w * row b y w :=
    Finset.sum_nonneg fun w _ => hn2 w
  omega

/-- A side triangle would need eighteen distinct neighbours among the
sixteen vertices off the side. -/
theorem no_triangle {i : I} (hi : i ≠ c) {x y z : V}
    (hx : x ∈ side i) (hy : y ∈ side i) (hz : z ∈ side i)
    (hxy : row b x y = 1) (hxz : row b x z = 1) (hyz : row b y z = 1) : False := by
  have hyx : row b y x = 1 := (h.hA.symm _ _).trans hxy
  have hzx : row b z x = 1 := (h.hA.symm _ _).trans hxz
  have hzy : row b z y = 1 := (h.hA.symm _ _).trans hyz
  have L (w) : row b x w + row b y w + row b z w ≤
      1 + row b x w * row b y w + row b x w * row b z w + row b y w * row b z w := by
    have bit (u) : row b u w = 0 ∨ row b u w = 1 := h.hA.binary _ _
    rcases bit x with hx|hx <;> rcases bit y with hy|hy <;> rcases bit z with hz|hz <;>
      rw [hx,hy,hz] <;> decide
  have H := Finset.sum_le_sum (s := Finset.univ \ side i) (fun w _ => L w)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_sdiff_of_subset
    (Finset.subset_univ _), Finset.card_univ, (side_facts i hi).1,
    show Fintype.card V = 22 by decide +kernel, nsmul_eq_mul,
    triangle_external h hi hx hy hz hxy hxz hyz,
    triangle_external h hi hy hx hz hyx hyz hxz,
    triangle_external h hi hz hx hy hzx hzy hxy,
    triangle_blank h hi hx hy hz hxy hxz hyz,
    triangle_blank h hi hx hz hy hxz hxy hzy,
    triangle_blank h hi hy hz hx hyz hyx hzx] at H
  omega

#print axioms side_total
#print axioms across_degree
#print axioms no_triangle
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
