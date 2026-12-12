module
public import LeapsInBounds.Proofs.BookRamseyDefectClose
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


abbrev p : QModel := threeCases[2].model
abbrev V := Fin p.n
abbrev C := Fin p.m
abbrev Mat := V → V → ℤ

def card (s : Finset V) : ℤ := s.card
def ct (r : Mat) (x : V) (s : Finset V) := ∑ y ∈ s, r x y
def totalDot (r : Mat) (x y : V) := ∑ z, r x z * r y z

def E : Finset V := bitmaskToFinset p.n 15
def S : Finset V := bitmaskToFinset p.n 4194288
def color (x : V) : C :=
  if x.val < 10 then ⟨0,by decide⟩ else if x.val < 16 then ⟨1,by decide⟩ else ⟨2,by decide⟩
def hue (i : C) : Finset V := S.filter fun x => color x = i
def one (x y : V) : ℤ := if color x = color y then 1 else 0
def dot (r : Mat) (x y : V) := ∑ z ∈ S, r x z * r y z
def pin (r : Mat) (x : V) := E.filter fun i => r x i = 1

theorem cardE : card E = 4 := by decide +kernel
theorem cardS : card S = 18 := by decide +kernel
theorem cardHue : ∀ i, card (hue i) = 6 := by decide +kernel
theorem sep : Disjoint E S := by decide +kernel
theorem partition (f : V → ℤ) :
    (∑ i, f i) = (∑ i ∈ E, f i) + ∑ i ∈ S, f i := by
  rw [← Finset.sum_union sep, show E ∪ S = Finset.univ by decide +kernel]

theorem channels (f : V → ℤ) :
    (∑ i ∈ S, f i) = ∑ k : C, ∑ i ∈ hue k, f i := by
  simp only [hue, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

structure Model (r d : Mat) : Prop where
  bit : ∀ i j, r i j = 0 ∨ r i j = 1
  sym : ∀ i j, r i j = r j i
  loop : ∀ i, r i i = 0
  nn : ∀ i j, 0 ≤ d i j
  dn : ∀ i, d i i = 0
  e : ∀ x ∈ S, ct r x E = 2
  s : ∀ x ∈ S, ct r x S = 6
  pop : ∀ i ∈ E, ct r i S = 9
  per : ∀ i ∈ E, ∀ k, ct r i (hue k) = 3
  ee : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → dot r i j ≤ 4
  se : ∀ x ∈ S, ∀ i ∈ E, dot r x i + 2*r x i = 4
  ss : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    dot r x y + card (pin r x ∩ pin r y) + 2*r x y + d x y + one x y = 4
  charge : ∀ x ∈ S, ∀ k, ct d x (hue k) = if color x = k then 1 else 2

variable {A : Fin 25 → Fin 25 → ℤ}
    {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
    {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem actual_pair (hr : RealizedQuot p A a b) (i j : V) (hne : i ≠ j) :
    totalDot (fun z w => A (b z).1 (b w).1) i j + 2*A (b i).1 (b j).1 +
      deficit 2 9 A (b i).1 (b j).1 =
      4 - bitCountN p.m (p.M.getD i.val 0 &&& p.M.getD j.val 0) := by
  obtain ⟨hd,hc⟩ := low_high_disjoint_cover A
  have hl : (∑ t ∈ lowVertices A, A t (b i).1 * A t (b j).1) =
      (bitCountN p.m (p.M.getD i.val 0 &&& p.M.getD j.val 0) : ℤ) := by
    rw [sum_over_L a, bitCountN_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hr.hM_spec t i, hr.hM_spec t j, Nat.testBit_and]
    cases (p.M.getD i.val 0).testBit t.val <;>
      cases (p.M.getD j.val 0).testBit t.val <;> simp
  have H := high_pair_deficit_formula hr.hA hd hc
    (fun he => hne (b.injective (Subtype.ext he))) (high_deg_eq_9 hr.hdeg b i)
    (high_deg_eq_9 hr.hdeg b j)
  rw [hl, sum_over_H b] at H
  dsimp only [totalDot, V] at H ⊢
  omega


theorem rem0 : ∀ i : C, p.rem i.val = 0 := by decide +kernel

theorem counts (hr : RealizedQuot p A a b) (x : V) (i : C) :
    ct (fun z w => A (b z).1 (b w).1) x (hue i) = if x ∈ E then 3 else 2 := by
  have H := mixed_count_bounds hr i x
  simp only [QModel.loCap, rem0, Nat.sub_zero] at H
  have eq := le_antisymm H.2 H.1
  have he : ∀ i : C, Finset.univ.filter (fun w : V => (p.M.getD w.val 0).testBit i.val) = hue i :=
    by decide +kernel
  have hc : ∀ x : V, ∀ i : C, (p.hiCap (p.M.getD x.val 0) i.val : ℤ) =
      if x ∈ E then 3 else 2 := by decide +kernel
  rw [← Finset.sum_filter, he, hc] at eq
  exact eq

theorem charges (hr : RealizedQuot p A a b) (x : V) (i : C) :
    ct (fun z w => deficit 2 9 A (b z).1 (b w).1) x (hue i) =
      if x ∈ E then 0 else if color x = i then 1 else 2 := by
  have zero (j : C) : deficit 2 9 A (a j).1 (b x).1 = 0 := by
    have hs := rem_eq_mix_sum hr j
    rw [rem0, Nat.cast_zero] at hs
    exact le_antisymm ((Finset.single_le_sum (f := fun z => deficit 2 9 A (a j).1 (b z).1)
      (fun _ _ => deficit_nonnegative hr.hA _ _) (Finset.mem_univ x)).trans_eq hs.symm)
      (deficit_nonnegative hr.hA _ _)
  have H := quotient_column_bounds hr x i
  simp only [zero, rem0, mul_zero, Finset.sum_const_zero, Nat.cast_zero, add_zero, sub_zero] at H
  have eq := le_antisymm H.2 H.1
  have he : ∀ i : C, Finset.univ.filter (fun w : V => (p.M.getD w.val 0).testBit i.val) = hue i :=
    by decide +kernel
  have ht : ∀ x : V, ∀ i : C, p.baseTheta x i =
      if x ∈ E then 0 else if color x = i then 1 else 2 := by decide +kernel
  simp only [QModel.incM,ite_mul,one_mul,zero_mul] at eq
  rw [← Finset.sum_filter, he, ht] at eq
  exact eq

theorem total (hr : RealizedQuot p A a b) (x : V) :
    ct (fun z w => A (b z).1 (b w).1) x E = (if x ∈ E then 0 else 2) ∧
    ct (fun z w => A (b z).1 (b w).1) x S = (if x ∈ E then 9 else 6) := by
  have hd := high_deg_eq_9 hr.hdeg b x
  obtain ⟨hl,hc⟩ := low_high_disjoint_cover A
  unfold deg at hd
  have hs := Finset.sum_union hl (f := A (b x).1)
  rw [hc] at hs
  rw [hs, mv_deg_eq hr x, sum_over_H b, partition] at hd
  have hm : ∀ x : V, (bitCountN p.m (p.M.getD x.val 0) : ℤ) =
      if x ∈ E then 0 else 1 := by decide +kernel
  rw [hm] at hd
  have hS := channels (fun w => A (b x).1 (b w).1)
  have h₁ (i : C) : (∑ w ∈ hue i, A (b x).1 (b w).1) = if x ∈ E then 3 else 2 := counts hr x i
  rw [Finset.sum_congr rfl (fun i _ => h₁ i), Finset.sum_const,
    show (Finset.univ : Finset C).card = 3 by decide +kernel, nsmul_eq_mul] at hS
  unfold ct
  dsimp only [V] at *
  split_ifs at * <;> omega


theorem split_dot {r : Mat} (h : ∀ i j, r i j = 0 ∨ r i j = 1) (x y) :
    totalDot r x y = card (pin r x ∩ pin r y) + dot r x y := by
  rw [totalDot,partition]
  refine congrArg (· + dot r x y) ?_
  have he : pin r x ∩ pin r y = E.filter fun z => r x z = 1 ∧ r y z = 1 := by
    ext z; simp [pin]; tauto
  rw [he,card,Finset.card_filter,Nat.cast_sum]
  exact Finset.sum_congr rfl fun z _ => by
    rcases h x z with hx|hx <;> rcases h y z with hy|hy <;> simp [hx,hy]

theorem actual (hr : RealizedQuot p A a b) :
    Model (fun x y => A (b x).1 (b y).1) (fun x y => deficit 2 9 A (b x).1 (b y).1) := by
  let r := fun x y => A (b x).1 (b y).1
  have hb : ∀ x y, r x y = 0 ∨ r x y = 1 := fun _ _ => hr.hA.binary _ _
  have hd (i j : V) (hi : i ∈ E) (hj : j ∈ S) : deficit 2 9 A (b j).1 (b i).1 = 0 := by
    have H := charges hr i (color j)
    rw [if_pos hi] at H
    rw [deficit_symm hr.hA]
    exact le_antisymm ((Finset.single_le_sum
      (f := fun w => deficit 2 9 A (b i).1 (b w).1) (fun _ _ => deficit_nonnegative hr.hA _ _)
      (show j ∈ hue (color j) by simp [hue,hj])).trans_eq H) (deficit_nonnegative hr.hA _ _)
  refine ⟨hb,fun _ _ => hr.hA.symm _ _,fun _ => hr.hA.loopless _,
    fun _ _ => deficit_nonnegative hr.hA _ _,fun _ => deficit_diag hr.hA _,
    fun x hx => (total hr x).1.trans (if_neg (Finset.disjoint_right.mp sep hx)),
    fun x hx => (total hr x).2.trans (if_neg (Finset.disjoint_right.mp sep hx)),
    fun i hi => (total hr i).2.trans (if_pos hi),
    fun i hi k => (counts hr i k).trans (if_pos hi),?_,?_,?_,
    fun x hx k => (charges hr x k).trans (if_neg (Finset.disjoint_right.mp sep hx))⟩
  · intro i hi j hj hn
    have H := actual_pair hr i j hn
    rw [split_dot hb] at H
    have := deficit_nonnegative hr.hA (b i).1 (b j).1
    have : 0 ≤ A (b i).1 (b j).1 := by rcases hr.hA.binary (b i).1 (b j).1 with e|e <;> omega
    change dot r i j ≤ 4
    unfold card at H
    omega
  · intro x hx i hi
    have H := actual_pair hr x i (fun he => Finset.disjoint_left.mp sep hi (he ▸ hx))
    have hc : pin r i = ∅ := by
      have he : card (pin r i) = ct r i E := by
        rw [card,pin,Finset.card_filter,Nat.cast_sum]
        exact Finset.sum_congr rfl fun z _ => by rcases hb i z with hz|hz <;> simp [hz]
      rw [(total hr i).1, if_pos hi,card] at he
      exact Finset.card_eq_zero.mp (by omega)
    have hm := (show ∀ i ∈ E, ∀ x : V, bitCountN p.m
      (p.M.getD x.val 0 &&& p.M.getD i.val 0) = 0 by decide +kernel) i hi x
    rw [split_dot hb,hc,Finset.inter_empty,hd i x hi hx,hm] at H
    simpa [card] using H
  · intro x hx y hy hn
    have H := actual_pair hr x y hn
    have hm := (show ∀ x ∈ S, ∀ y ∈ S, (bitCountN p.m
      (p.M.getD x.val 0 &&& p.M.getD y.val 0) : ℤ) = one x y by decide +kernel) x hx y hy
    rw [split_dot hb,hm] at H
    change dot r x y + card (pin r x ∩ pin r y) + 2*A (b x).1 (b y).1 +
      deficit 2 9 A (b x).1 (b y).1 + one x y = 4
    omega

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles
