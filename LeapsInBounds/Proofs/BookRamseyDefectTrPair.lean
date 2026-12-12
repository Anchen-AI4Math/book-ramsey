module
public import LeapsInBounds.Proofs.BookRamseyDefectTrWeight
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


structure Trace where
  e : Slot → ℤ
  p : Pivot → ℤ
  c : Pivot

def Trace.score (w : Trace) (u : Finset Slot) (v : Finset Pivot) :=
  (∑ x ∈ u, w.e x) + ∑ i ∈ v, w.p i

def Trace.shared (w : Trace) (v : Finset Pivot) := ∑ i ∈ v, (1-spike w.c i)

def pairScore (k : Form) (t : Block) (w z : Trace) (j : ℤ)
    (u : Finset Slot) (v : Finset Pivot) (a b q : ℤ) :=
  (∑ x, residual q (valECol k t u v x + a*w.e x + b*z.e x)) +
  (∑ i, residual q (valPCol k u v i + a*w.p i + b*z.p i)) +
  residual q (w.score u v + a + b*j) + residual q (z.score u v + a*j+b)

def pairBound (w z : Trace) (u : Finset Slot) (v : Finset Pivot) (a b q : ℤ) :=
  cap (u.card + (v.card : ℤ)) v.card a b (w.shared v) (z.shared v) (spike w.c z.c) q

variable {r d : Mat} {k : Form} {x y : V} {c e : Pivot}

theorem commonE : ∀ x : V, ∀ z ∈ E, common x z = 0 := by decide +kernel

namespace Layout
variable (s : Layout r k) (h : Frame r d)

def view (x : V) (c : Pivot) : Trace := ⟨fun z => r x (s.ex z),fun i => r x (s.pv i),c⟩

theorem sharedV (hx : s.tagged x c) (u v) :
    (∑ z ∈ s.choose u v, common x z) = (s.view x c).shared v := by
  rw [s.split]
  simp [Trace.shared,view,commonE x _ (s.em _),s.colMark hx]

theorem extE (hx : x ∈ S) (z) : closed r x (s.ex z) = r x (s.ex z) := by
  have hn : x ≠ s.ex z := fun he => Finset.disjoint_left.mp es (s.em z) (he ▸ hx)
  simp [closed,spike,hn]

theorem extP (hx : x ∈ S) (i) : closed r x (s.pv i) = r x (s.pv i) := by
  have hn : x ≠ s.pv i := fun he => Finset.disjoint_left.mp ps (s.pm i) (he ▸ hx)
  simp [closed,spike,hn]

theorem size (u v) : card (s.choose u v) = u.card + (v.card : ℤ) := by
  have hc := s.split u v (fun _ => 1)
  simpa only [card,Finset.sum_const,nsmul_eq_mul,mul_one] using hc

theorem flags (u v) : (∑ z ∈ s.choose u v, flagP z) = v.card := by
  have hf (x) : flagP (s.ex x) = 0 := if_neg (Finset.disjoint_left.mp ep (s.em x))
  have hg (i) : flagP (s.pv i) = 1 := if_pos (s.pm i)
  rw [s.split]
  simp [hf,hg]

theorem bE (u v z) : bundle r (s.choose u v) (s.ex z) = valECol k s.block u v z := by
  rw [bundle,s.split]
  simp [closed,spike,s.ei.eq_iff,s.inc,show ∀ i, s.pv i ≠ s.ex z from fun i => (s.sep z i).symm,valECol,block]

include h

theorem bP (u v i) : bundle r (s.choose u v) (s.pv i) = valPCol k u v i := by
  rw [bundle,s.split]
  simp [closed,spike,s.pi.eq_iff,s.rev h,s.sep,
    show ∀ j, r (s.pv j) (s.pv i) = 0 from fun j => h.independent (s.pm j) (s.pm i),valPCol]

theorem bS (u v) (hx : x ∈ S) (c) :
    bundle r (s.choose u v) x = (s.view x c).score u v := by
  have hs (z) : closed r z x = closed r x z := by
    simp [closed,spike,h.sym z x,eq_comm (a := z) (b := x)]
  rw [bundle,s.split]
  simp only [hs,s.extE hx,s.extP hx,Trace.score,view]

set_option maxHeartbeats 900000 in
theorem pair_moment (hx : s.tagged x c) (hy : s.tagged y e) (hn : x ≠ y)
    (u v) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℤ) :
    pairScore k s.block (s.view x c) (s.view y e) (r x y) u v a b q ≤
      pairBound (s.view x c) (s.view y e) u v a b q := by
  have hx' := bandSing hx
  have hy' := bandSing hy
  have H := h.weighted_moment (s.safe u v) hx' hy' hn ha hb q
  rw [partition,s.sumE,s.sumP,s.size,s.flags,s.sharedV hx,s.sharedV hy,s.colCommon hx hy] at H
  let f := weighted r (s.choose u v) x y a b
  have hS : residual q (f x) + residual q (f y) ≤ ∑ z ∈ S, residual q (f z) := by
    rw [← Finset.sum_pair (f := fun z => residual q (f z)) hn]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset hx' (Finset.singleton_subset_iff.mpr hy')) (fun _ _ _ => residual_nn _ _)
  have h1 : f x = (s.view x c).score u v + a + b*r x y := by
    simp [f,weighted,s.bS h u v hx' c,closed,spike,h.loop,hn.symm,h.sym y x]
  have h2 : f y = (s.view y e).score u v + a*r x y + b := by
    simp [f,weighted,s.bS h u v hy' e,closed,spike,h.loop,hn]
  rw [h1,h2] at hS
  have he (z) : f (s.ex z) = valECol k s.block u v z + a*(s.view x c).e z + b*(s.view y e).e z := by
    simp only [f,weighted,s.bE,s.extE hx',s.extE hy',view]
  have hp (i) : f (s.pv i) = valPCol k u v i + a*(s.view x c).p i + b*(s.view y e).p i := by
    simp only [f,weighted,s.bP h,s.extP hx',s.extP hy',view]
  unfold pairScore pairBound
  rw [add_assoc _ (residual _ _) (residual _ _)]
  simp_rw [← he,← hp]
  exact le_trans (add_le_add_right hS _) H

end Layout
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
