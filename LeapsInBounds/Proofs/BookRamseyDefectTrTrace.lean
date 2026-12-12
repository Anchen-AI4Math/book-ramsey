module
public import LeapsInBounds.Proofs.BookRamseyDefectTrPair
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


def oneScore (k : Form) (t : Block) (w : Trace)
    (u : Finset Slot) (v : Finset Pivot) (a q : ℤ) :=
  (∑ x, residual q (valECol k t u v x + a*w.e x)) +
  (∑ i, residual q (valPCol k u v i + a*w.p i)) +
  residual q (w.score u v + a)

def oneBound (w : Trace) (u : Finset Slot) (v : Finset Pivot) (a q : ℤ) :=
  cap (u.card + (v.card : ℤ)) v.card a 0 (w.shared v) 0 0 q

def stamp (m : ℕ) (i : ℕ) : ℤ := if m.testBit i then 1 else 0

/-- Small masks are guessed by the generator. Any exact row with
these bits must obey all the constraints below. -/
def decode (m : ℕ) (c : Pivot) : Trace :=
  ⟨fun x => stamp m x.val,fun i => stamp m (7 + i.val),c⟩

variable {r d : Mat} {k : Form} {x y : V} {c e : Pivot}

namespace Layout
variable (s : Layout r k) (h : Frame r d)

def reads (x : V) (w : Trace) := s.tagged x w.c ∧ s.view x w.c = w

include h

theorem encoded (hx : s.tagged x c) :
    ∃ m < 1024, s.reads x (decode m c) := by
  let f (i : ℕ) := if he : i < 7 then decide (r x (s.ex ⟨i,he⟩) = 1)
    else if hp : i-7 < 3 then decide (r x (s.pv ⟨i-7,hp⟩) = 1) else false
  let m := maskOfCond 10 f
  refine ⟨m,maskOfCond_lt 10 f,hx,?_⟩
  have hE (z : Slot) : stamp m z.val = r x (s.ex z) := by
    have hz := z.isLt
    unfold stamp m
    rw [testBit_maskOfCond,if_pos (show z.val < 10 by omega)]
    simp only [f,dif_pos hz,decide_eq_true_eq]
    change (if r x (s.ex z) = 1 then (1 : ℤ) else 0) = _
    split <;> have := h.bit x (s.ex z) <;> omega
  have hP (i : Pivot) : stamp m (7+i.val) = r x (s.pv i) := by
    have hi := i.isLt
    unfold stamp m
    rw [testBit_maskOfCond,if_pos (show 7+i.val < 10 by omega)]
    have he : ¬7 + i.val < 7 := by omega
    simp only [f,dif_neg he,Nat.add_sub_cancel_left,dif_pos hi,decide_eq_true_eq]
    change (if r x (s.pv i) = 1 then (1 : ℤ) else 0) = _
    split <;> have := h.bit x (s.pv i) <;> omega
  unfold view decode
  exact congrArg₂ (fun a b => Trace.mk a b c) (funext hE).symm (funext hP).symm

theorem one_moment {w} (hx : s.reads x w) (u v) {a : ℤ} (ha : 0 ≤ a) (q : ℤ) :
    oneScore k s.block w u v a q ≤ oneBound w u v a q := by
  have hd : ∀ x ∈ S, ∃ y ∈ S, x ≠ y := by decide +kernel
  obtain ⟨y,hy,hn⟩ := hd _ (bandSing hx.1)
  obtain ⟨e,he⟩ := s.tag hy
  have H := s.pair_moment h hx.1 he hn u v ha le_rfl q
  rw [hx.2] at H
  unfold pairScore pairBound at H
  unfold oneScore oneBound
  simp only [Triad.cap,mul_zero,zero_mul,add_zero] at H ⊢
  have := residual_nn q ((s.view y e).score u v + a*r x y)
  omega

theorem two_moment {w z} (hx : s.reads x w) (hy : s.reads y z) (hn : x ≠ y)
    (u v) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℤ) :
    pairScore k s.block w z (r x y) u v a b q ≤ pairBound w z u v a b q := by
  have H := s.pair_moment h hx.1 hy.1 hn u v ha hb q
  rw [hx.2,hy.2] at H
  exact H

theorem enough {w} (hx : s.reads x w) :
    2 + (∑ i, w.p i) ≤ ∑ z, w.e z := by
  have H := h.cost x
  rw [valS _ (bandSing hx.1),ct,ct,s.sumP,s.sumE] at H
  rw [← hx.2]
  exact H

theorem pivotCap {w} (hx : s.reads x w) (j) :
    (∑ z, w.e z * contact k z j) + 2*w.p j + (1-spike w.c j) ≤ 4 := by
  have H := h.pair x (s.pv j) (fun he =>
    Finset.disjoint_left.mp ps (s.pm j) (he ▸ bandSing hx.1))
  rw [dot,partition,s.sumE,s.sumP,s.colMark hx.1] at H
  have h0 (i) : r (s.pv j) (s.pv i) = 0 := h.independent (s.pm j) (s.pm i)
  simp only [s.inc,h0,mul_zero,Finset.sum_const_zero] at H
  have hd := h.nn x (s.pv j)
  have hq : 0 ≤ ∑ z ∈ S, r x z * r (s.pv j) z :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (h.nnr _ _) (h.nnr _ _))
  rw [← hx.2]
  simp only [view]
  omega

end Layout
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
