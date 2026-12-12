module
public import LeapsInBounds.Proofs.BookRamseyDefectTrMoment
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


abbrev Block := Slot → Slot → ℤ
def contact (k : Form) (x : Slot) (i : Pivot) := edgeBit (shape k x) i

def valECol (k : Form) (t : Block) (u : Finset Slot) (v : Finset Pivot) (x : Slot) :=
  (∑ y ∈ u, (t y x + spike y x)) + ∑ i ∈ v, contact k x i
def valPCol (k : Form) (u : Finset Slot) (v : Finset Pivot) (i : Pivot) :=
  (∑ y ∈ u, contact k y i) + ∑ j ∈ v, spike j i

structure Model (k : Form) (t : Block) : Prop where
  bit : ∀ x y, t x y = 0 ∨ t x y = 1
  sym : ∀ x y, t x y = t y x
  loop : ∀ x, t x x = 0
  row : ∀ x, (∑ i, contact k x i) ≤ ∑ y, t x y
  col : ∀ x i, (∑ y, t x y * contact k y i) + 2*contact k x i ≤ 4
  pair : ∀ x y, x ≠ y →
      2*t x y + (∑ z, t x z*t y z) + (∑ i, contact k x i * contact k y i) ≤ 4
  moment : ∀ u v q, (∑ x, residual q (valECol k t u v x)) +
    (∑ i, residual q (valPCol k u v i)) ≤ momentCap (u.card + (v.card : ℤ)) v.card q

variable {r d : Mat} {k : Form}
namespace Layout
variable (s : Layout r k) (h : Frame r d)

def ex (x : Slot) := (s.e x).1
def pv (i : Pivot) := (s.piv i).1
def block (x y) := r (s.ex x) (s.ex y)
theorem em (x) : s.ex x ∈ E := (s.e x).2
theorem pm (i) : s.pv i ∈ P := (s.piv i).2
theorem ei : Function.Injective s.ex := fun _ _ he => s.e.injective (Subtype.ext he)
theorem pi : Function.Injective s.pv := fun _ _ he => s.piv.injective (Subtype.ext he)
theorem sep (x i) : s.ex x ≠ s.pv i := fun he =>
  Finset.disjoint_left.mp ep (s.em x) (he.symm ▸ s.pm i)

theorem sumE (f : V → ℤ) : (∑ z ∈ E, f z) = ∑ x, f (s.ex x) := by
  unfold ex
  rw [s.e.sum_comp (fun z => f z.1), ← Finset.sum_attach]; rfl
theorem sumP (f : V → ℤ) : (∑ z ∈ P, f z) = ∑ i, f (s.pv i) := by
  unfold pv
  rw [s.piv.sum_comp (fun z => f z.1), ← Finset.sum_attach]; rfl

def choose (u : Finset Slot) (v : Finset Pivot) : Finset V :=
  (u.image s.ex) ∪ (v.image s.pv)

theorem safe (u v) : s.choose u v ⊆ E ∪ P := by
  exact Finset.union_subset_union (Finset.image_subset_iff.mpr fun x _ => s.em x)
    (Finset.image_subset_iff.mpr fun i _ => s.pm i)

theorem split (u v) (f : V → ℤ) : (∑ z ∈ s.choose u v, f z) =
    (∑ x ∈ u, f (s.ex x)) + ∑ i ∈ v, f (s.pv i) := by
  have hd : Disjoint (u.image s.ex) (v.image s.pv) :=
    ep.mono (Finset.image_subset_iff.mpr fun x _ => s.em x)
      (Finset.image_subset_iff.mpr fun i _ => s.pm i)
  rw [choose,Finset.sum_union hd,Finset.sum_image s.ei.injOn,Finset.sum_image s.pi.injOn]

theorem inc (i x) : r (s.pv i) (s.ex x) = contact k x i := s.hits i x

include h

theorem rev (x i) : r (s.ex x) (s.pv i) = contact k x i :=
  (h.sym _ _).trans (s.inc i x)

theorem moment (u v q) : (∑ x, residual q (valECol k s.block u v x)) +
    (∑ i, residual q (valPCol k u v i)) ≤ momentCap (u.card + (v.card : ℤ)) v.card q := by
  have he (x) : (∑ z ∈ s.choose u v, closed r z (s.ex x)) = valECol k s.block u v x := by
    rw [s.split]
    simp [closed,spike,s.ei.eq_iff,s.inc,show ∀ i, s.pv i ≠ s.ex x from fun i => (s.sep x i).symm,valECol,block]
  have hp (i) : (∑ z ∈ s.choose u v, closed r z (s.pv i)) = valPCol k u v i := by
    rw [s.split]
    simp [closed,spike,s.pi.eq_iff,s.rev h,s.sep,
      show ∀ j, r (s.pv j) (s.pv i) = 0 from fun j => h.independent (s.pm j) (s.pm i),valPCol]
  have hc := s.split u v (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  have hv : (∑ z ∈ s.choose u v, flagP z) = v.card := by
    have hf (x) : flagP (s.ex x) = 0 := if_neg (Finset.disjoint_left.mp ep (s.em x))
    have hg (i) : flagP (s.pv i) = 1 := if_pos (s.pm i)
    rw [s.split]
    simp [hf,hg]
  have H := h.closed_moment _ (s.safe u v) q
  rw [card,hc,hv,s.sumE,s.sumP] at H
  simp_rw [he,hp] at H
  exact H

theorem cap {i j} (hn : i ≠ j) :
    (∑ x, r i (s.ex x) * r j (s.ex x)) + (∑ u, r i (s.pv u) * r j (s.pv u)) +
    2*r i j ≤ 4 := by
  have hp := h.pair i j hn
  rw [dot,partition,s.sumE,s.sumP] at hp
  have hc : 0 ≤ ∑ z ∈ S, r i z * r j z :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (h.nnr _ _) (h.nnr _ _)
  have hd := h.nn i j
  have hw : 0 ≤ common i j := Int.natCast_nonneg _
  omega

theorem model : Model k s.block := by
  refine ⟨fun _ _ => h.bit _ _,fun _ _ => h.sym _ _,fun _ => h.loop _,?_,?_,?_,s.moment h⟩
  · intro x
    have hc := h.cost (s.ex x)
    rw [valE _ (s.em x),ct,ct,s.sumP,s.sumE] at hc
    simpa only [s.rev h,mul_zero,zero_add,block] using hc
  · intro x i
    have hc := s.cap h (s.sep x i)
    have h0 (j) : r (s.pv i) (s.pv j) = 0 := h.independent (s.pm i) (s.pm j)
    simpa only [s.inc,s.rev h,h0,mul_zero,Finset.sum_const_zero,add_zero,block] using hc
  · intro x y hn
    have hc := s.cap h (s.ei.ne hn)
    simp_rw [s.rev h] at hc
    unfold block
    omega

end Layout
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
