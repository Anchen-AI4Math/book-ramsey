module
public import LeapsInBounds.Proofs.BookRamseyDefectPathShapes

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def pos (i : I) (j : Fin 6) : V := ⟨(if i = l then 9 else 15) + j.val, by
  change _ < 22; split <;> omega⟩

theorem indexed : ∀ i : I, i ≠ c →
    (∀ j, pos i j ∈ side i) ∧
    (∀ j k, pos i j = pos i k → j = k) ∧
    (∀ x ∈ side i, ∃ j, pos i j = x) := by decide +kernel

theorem sum_side (i : I) (hi : i ≠ c) (f : V → ℤ) :
    (∑ j, f (pos i j)) = ∑ x ∈ side i, f x := by
  obtain ⟨hm,he,hs⟩ := indexed i hi
  refine Finset.sum_bij (fun j _ => pos i j) (fun j _ => hm j)
    (fun j _ k _ => he j k) ?_ (fun _ _ => rfl)
  intro x hx
  obtain ⟨j,hj⟩ := hs x hx
  exact ⟨j,Finset.mem_univ _,hj⟩

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def localRow (b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}) (i : I) : Six :=
  fun j k => row b (pos i j) (pos i k)

variable (h : RealizedQuot p A a b)
include h

theorem double_nonedge {i : I} (hi : i ≠ c) :
    localRow b i 4 5 = 0 := by
  let x := pos i 4
  let y := pos i 5
  have he : x ≠ y := fun e => (show (4 : Fin 6) ≠ 5 by decide)
    ((indexed i hi).2.1 4 5 e)
  have hp := pair h x y he
  have hb : bitCountN p.m (label x &&& label y) = 2 :=
    (show ∀ i : I, i ≠ c → bitCountN p.m (label (pos i 4) &&& label (pos i 5)) = 2
      by decide +kernel) i hi
  rw [hb] at hp
  have hn : 0 ≤ d b x y := deficit_nonnegative h.hA _ _
  have B (x y : V) : row b x y = 0 ∨ row b x y = 1 := h.hA.binary _ _
  have N (x y : V) : 0 ≤ row b x y := by have := B x y; omega
  have lo (z w : V) (hz : label z = 3 ∨ label z = 5)
      (hw : label w = label z) (hadj : row b z w = 1) : 4 ≤ ct (row b z) 0 := by
    have hs := (show ∀ z : V, label z = 3 ∨ label z = 5 →
      mass z = 2 ∧ p.incM z c = 1 by decide +kernel) z hz
    have hl := Finset.single_le_sum (f := row b z) (fun a _ => N z a)
      (show w ∈ Refine.fibre label (label z) by simp [Refine.fibre,hw])
    change _ ≤ ct (row b z) (label z) at hl
    have h3 := ct_nonneg _ (N z) 3
    have h5 := ct_nonneg _ (N z) 5
    have hv := N z v
    have hm := unit h z
    have H := empty_neighbours h z
    rcases hz with e|e <;> rw [e] at hl <;> omega
  have E : label x = label y ∧ (label x = 3 ∨ label x = 5) :=
    (show ∀ i : I, i ≠ c → label (pos i 4) = label (pos i 5) ∧
      (label (pos i 4) = 3 ∨ label (pos i 4) = 5) by decide +kernel) i hi
  change row b x y = 0
  rcases B x y with H|H
  · exact H
  have hx := lo x y E.2 E.1.symm H
  have hy := lo y x (by rw [← E.1]; exact E.2) E.1 ((h.hA.symm _ _).trans H)
  let S := Refine.fibre label 0
  have L (w) : row b x w + row b y w ≤ 1 + row b x w * row b y w := by
    rcases B x w with u|u <;> rcases B y w with l|l <;> rw [u,l] <;> decide
  have hl := Finset.sum_le_sum (s := S) (fun w _ => L w)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,Finset.sum_const,
    show S.card = 7 by unfold S; decide +kernel, nsmul_eq_mul] at hl
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w => row b x w * row b y w)
    (Finset.subset_univ S) (fun w _ _ => mul_nonneg (N x w) (N y w))
  change (∑ w ∈ S, row b x w * row b y w) ≤ ∑ w, row b x w * row b y w at hu
  change 4 ≤ ∑ w ∈ S, row b x w at hx
  change 4 ≤ ∑ w ∈ S, row b y w at hy
  omega

omit h in
private theorem patterns : ∀ t ∈ twelve, ∀ i : I, i ≠ c →
      (val t.1 (pos i 4) = 0 ∧
        2 - p.incM (pos i 0) c - val t.1 (pos i 0) = 1 ∧
        2 - p.incM (pos i 1) c - val t.1 (pos i 1) = 1 ∧
        2 - p.incM (pos i 2) c - val t.1 (pos i 2) = 2 ∧
        2 - p.incM (pos i 3) c - val t.1 (pos i 3) = 2 ∧
        2 - p.incM (pos i 4) c - val t.1 (pos i 4) = 1 ∧
        2 - p.incM (pos i 5) c - val t.1 (pos i 5) = 1) ∨
      (val t.1 (pos i 4) = 1 ∧
        2 - p.incM (pos i 0) c - val t.1 (pos i 0) = 1 ∧
        2 - p.incM (pos i 1) c - val t.1 (pos i 1) = 2 ∧
        2 - p.incM (pos i 2) c - val t.1 (pos i 2) = 2 ∧
        2 - p.incM (pos i 3) c - val t.1 (pos i 3) = 2 ∧
        2 - p.incM (pos i 4) c - val t.1 (pos i 4) = 0 ∧
        2 - p.incM (pos i 5) c - val t.1 (pos i 5) = 1) := by decide +kernel

omit h in
theorem sides_of_reduced {t : Choice} (ht : t ∈ twelve) (hr : Reduced a b t)
    (i : I) (hi : i ≠ c) :
    (val t.1 (pos i 4) = 0 ∧ (fork (localRow b i) ∨ chain (localRow b i))) ∨
    (val t.1 (pos i 4) = 1 ∧ line (localRow b i)) := by
  have h := hr.1
  let R := localRow b i
  have loop (j) : R j j = 0 := h.hA.loopless _
  have sym (j k) : R j k = R k j := h.hA.symm _ _
  have bit (j k) : 0 ≤ R j k ∧ R j k ≤ 1 := by
    have : R j k = 0 ∨ R j k = 1 := h.hA.binary _ _
    omega
  have mem := (indexed i hi).1
  have fact (j : Fin 6) : (∑ k, R j k) = 2 - p.incM (pos i j) c - val t.1 (pos i j) := by
    have hs := sum_side i hi (row b (pos i j))
    change (∑ k, R j k) = inside b i (pos i j) at hs
    rw [hs,side_degree h hi (mem j),show row b (pos i j) v = row b v (pos i j)
      from h.hA.symm _ _,hr.2.1]
  simp_rw [Fin.sum_univ_def] at fact
  have d0 := fact 0
  change R 0 0 + (R 0 1 + (R 0 2 + (R 0 3 + (R 0 4 + (R 0 5 + (0)))))) = _ at d0
  rw [loop] at d0
  have d1 := fact 1
  change R 1 0 + (R 1 1 + (R 1 2 + (R 1 3 + (R 1 4 + (R 1 5 + (0)))))) = _ at d1
  rw [loop,sym 1 0] at d1
  have d2 := fact 2
  change R 2 0 + (R 2 1 + (R 2 2 + (R 2 3 + (R 2 4 + (R 2 5 + (0)))))) = _ at d2
  rw [loop,sym 2 0,sym 2 1] at d2
  have d3 := fact 3
  change R 3 0 + (R 3 1 + (R 3 2 + (R 3 3 + (R 3 4 + (R 3 5 + (0)))))) = _ at d3
  rw [loop,sym 3 0,sym 3 1,sym 3 2] at d3
  have d4 := fact 4
  change R 4 0 + (R 4 1 + (R 4 2 + (R 4 3 + (R 4 4 + (R 4 5 + (0)))))) = _ at d4
  rw [loop,sym 4 0,sym 4 1,sym 4 2,sym 4 3] at d4
  have d5 := fact 5
  change R 5 0 + (R 5 1 + (R 5 2 + (R 5 3 + (R 5 4 + (R 5 5 + (0)))))) = _ at d5
  rw [loop,sym 5 0,sym 5 1,sym 5 2,sym 5 3,sym 5 4] at d5
  rcases patterns t ht i hi with h₀|h₁
  · left; refine ⟨h₀.1,ordinary_shape R bit ?_ (double_nonedge h hi)⟩
    unfold ordinary
    omega
  · right; refine ⟨h₁.1,special_shape R bit ?_ ?_⟩
    · unfold special
      omega
    have h12 := bit 1 2
    have h13 := bit 1 3
    have h23 := bit 2 3
    by_contra! hn
    exact no_triangle h hi (mem 1) (mem 2) (mem 3) (show R 1 2 = 1 by omega)
      (show R 1 3 = 1 by omega) (show R 2 3 = 1 by omega)

#print axioms double_nonedge
#print axioms sides_of_reduced
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
