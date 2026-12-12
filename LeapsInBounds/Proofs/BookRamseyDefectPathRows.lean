module
public import LeapsInBounds.Proofs.BookRamseyDefectExcess
public import LeapsInBounds.Proofs.BookRamseyDefectRefine

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/- In the path with no triple attachment, v is the unique high vertex
incident to both leaves. The centre is c, the leaves are l and r. -/
abbrev p := threeCases[0].model
abbrev I := Fin p.m
abbrev V := Fin p.n
abbrev v : V := ⟨21, by decide⟩
abbrev c : I := ⟨0, by decide⟩
abbrev l : I := ⟨1, by decide⟩
abbrev r : I := ⟨2, by decide⟩

def label (w : V) := p.M.getD w.val 0
def col (i : I) := Finset.univ.filter fun w : V => (label w).testBit i.val
def ct (f : V → ℤ) (k : ℕ) := ∑ w ∈ Refine.fibre label k, f w
def cap (w : V) (i : I) : ℤ := p.hiCap (label w) i.val
def mass (w : V) : ℤ := bitCountN p.m (label w)

theorem anchor : ∀ w : V, (w ∈ col l ∧ w ∈ col r) ↔ w = v := by decide +kernel

theorem split (f : V → ℤ) :
    (∑ w, f w) = ct f 0 + ct f 1 + ct f 2 + ct f 3 + ct f 4 + ct f 5 + ct f 6 ∧
    (∑ w ∈ col c, f w) = ct f 1 + ct f 3 + ct f 5 ∧
    (∑ w ∈ col l, f w) = ct f 2 + ct f 3 + ct f 6 ∧
    (∑ w ∈ col r, f w) = ct f 4 + ct f 5 + ct f 6 ∧
    ct f 6 = f v := by
  let F := Refine.fibre label
  have H : Finset.univ = F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4 ∪ F 5 ∪ F 6 ∧
      col c = F 1 ∪ F 3 ∪ F 5 ∧ col l = F 2 ∪ F 3 ∪ F 6 ∧ col r = F 4 ∪ F 5 ∪ F 6 ∧
      F 6 = {v} := by unfold F; decide +kernel
  unfold ct
  obtain ⟨h0,hc,hl,hr,h6⟩ := H
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h0]
    repeat rw [Finset.sum_union (by unfold F; decide +kernel)]
  · rw [hc]
    repeat rw [Finset.sum_union (by unfold F; decide +kernel)]
  · rw [hl]
    repeat rw [Finset.sum_union (by unfold F; decide +kernel)]
  · rw [hr]
    repeat rw [Finset.sum_union (by unfold F; decide +kernel)]
  · change ∑ w ∈ F 6, f w = f v
    rw [h6, Finset.sum_singleton]

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def row (b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}) (x y : V) := A (b x).1 (b y).1
def μ (a : I ≃ {u // u ∈ lowVertices A}) (b : V ≃ {u // u ∈ Finset.univ \ lowVertices A})
    (x : V) := deficit 2 9 A (a c).1 (b x).1

variable (h : RealizedQuot p A a b)
include h

theorem leaf_zero (i : I) (hi : i ≠ c) (z : Fin 25) :
    deficit 2 9 A (a i).1 z = 0 := by
  by_cases hz : z ∈ lowVertices A
  · obtain ⟨j,hj⟩ := a.surjective ⟨z,hz⟩
    have he := qEntry_eq_deficit h i j
    rw [hj, (show ∀ i j : I, p.qEntry i.val j.val = 0 by decide +kernel) i j] at he
    exact he.symm
  · obtain ⟨w,hw⟩ := b.surjective ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hz⟩⟩
    have hx := rem_eq_mix_sum h i
    rw [(show ∀ i : I, i ≠ c → p.rem i.val = 0 by decide +kernel) i hi, Nat.cast_zero] at hx
    have H := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => deficit_nonnegative h.hA
      (a i).1 (b w).1)).mp hx.symm w (Finset.mem_univ _)
    rw [hw] at H
    exact H

theorem deg_row (x : V) : (∑ w, row b x w) = 9 - mass x := by
  have hd := high_deg_eq_9 h.hdeg b x
  obtain ⟨hl,hc⟩ := low_high_disjoint_cover A
  unfold deg at hd
  have hs := Finset.sum_union hl (f := A (b x).1)
  rw [hc] at hs
  rw [hs, mv_deg_eq h x, sum_over_H b] at hd
  exact eq_sub_of_add_eq' hd

theorem mixed (x : V) (i : I) :
    (∑ w ∈ col i, row b x w) = cap x i - (if i = c then μ a b x else 0) := by
  have H := mix_eq_hiCap_sub h i x
  rw [← Finset.sum_filter] at H
  have he : deficit 2 9 A (a i).1 (b x).1 = if i = c then μ a b x else 0 := by
    split
    · subst i; rfl
    · exact leaf_zero h i ‹_› _
  rw [he] at H
  rw [H]
  exact (sub_sub_cancel _ _).symm

theorem pivot :
    (∑ w, row b v w) = 7 ∧ (∑ w ∈ col l, row b v w) = 2 ∧
    (∑ w ∈ col r, row b v w) = 2 ∧ (∑ w ∈ col c, row b v w) + μ a b v = 1 ∧
    (∑ w ∈ col c, row b v w) ≤ 1 := by
  have hn : 0 ≤ μ a b v := deficit_nonnegative h.hA _ _
  rw [deg_row h, mixed h v l, mixed h v r, mixed h v c,
    if_neg (show l ≠ c by decide), if_neg (show r ≠ c by decide), if_pos rfl,
    show mass v = 2 by decide +kernel, show cap v c = 1 by decide +kernel,
    show cap v l = 2 by decide +kernel, show cap v r = 2 by decide +kernel]
  omega

def tally (f : V → ℤ) := [ct f 0,ct f 1,ct f 2,ct f 3,ct f 4,ct f 5,ct f 6]

omit h in
theorem ct_nonneg (f : V → ℤ) (hf : ∀ w, 0 ≤ f w) (k : ℕ) : 0 ≤ ct f k :=
  Finset.sum_nonneg fun w _ => hf w

theorem pivot_rows :
    (μ a b v, tally (row b v)) ∈
      [(1,[3,0,2,0,2,0,0]),(0,[2,1,2,0,2,0,0]),
       (0,[3,0,1,1,2,0,0]),(0,[3,0,2,0,1,1,0])] := by
  obtain ⟨hd,hl,hr,hc,_⟩ := pivot h
  obtain ⟨ht,he,hx,hy,hv⟩ := split (row b v)
  rw [hd] at ht
  rw [hl] at hx
  rw [hr] at hy
  rw [he] at hc
  rw [show row b v v = 0 from h.hA.loopless _] at hv
  have hn : 0 ≤ μ a b v := deficit_nonnegative h.hA _ _
  have H := ct_nonneg (row b v) (fun w => by
    rcases h.hA.binary (b v).1 (b w).1 with e|e <;> simp [row,e])
  have h1 := H 1
  have h3 := H 3
  have h5 := H 5
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    tally, List.cons.injEq, and_true]
  omega

#print axioms pivot_rows
#print axioms leaf_zero
#print axioms pivot
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
