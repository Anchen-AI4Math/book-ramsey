module
public import LeapsInBounds.Proofs.BookRamseyDefectAnchorOverlap
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


abbrev I := Fin 6
abbrev Line := I → ℤ
abbrev Sub := I → I → ℤ

def left : Line := ![1,1,1,1,0,0]
def right : Line := ![0,1,1,1,1,0]

set_option maxHeartbeats 800000 in
private theorem combinatorial (m : Sub) (f g : Line)
    (hb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (hs : ∀ i j, m i j = m j i)
    (hl : ∀ i, m i i = 0)
    (he : ∀ i, i ≠ 5 → m i 0 + m i 1 + m i 2 + m i 3 + m i 4 + m i 5 = left i + right i)
    (hf : ∀ i, m i 0 + m i 1 + m i 2 + m i 3 + f i + 2 * left i = 4)
    (hg : ∀ i, m i 1 + m i 2 + m i 3 + m i 4 + g i + 2 * right i = 4)
    (hf₃ : ∀ i, f i ≤ 3) (hg₃ : ∀ i, g i ≤ 3)
    (hc : 2 * m 0 4 + f 0 + f 4 + g 0 + g 4 ≤ 10)
    (hu : ∀ i, i ≠ 0 → 2 * m 0 i + left 0 + left i + g 0 + g i ≤ 8)
    (hv : ∀ i, i ≠ 4 → 2 * m 4 i + right 4 + right i + f 4 + f i ≤ 8)
    (hz : ∀ i j, i ≠ j → 2 * m i j + left i + left j + right i + right j + m i 5 + m j 5 ≤ 7) :
    False := by
  have bound (i) (hn : i ≠ 5) : g i = 4 - left i - 3*right i + m i 0 + m i 5 ∧
      f i = 4 - 3*left i - right i + m i 4 + m i 5 := by
    have := he i hn
    have := hf i
    have := hg i
    omega
  have U := bound 0 (by decide)
  have V := bound 4 (by decide)
  rw [show left 0 = 1 from rfl,show right 0 = 0 from rfl,hl] at U
  rw [show left 4 = 0 from rfl,show right 4 = 1 from rfl,hl,hs 4 0] at V
  have := hf₃ 4
  have := hg₃ 0
  have := hb 0 5
  have := hb 4 5
  have := hb 0 4
  have h₀ : m 0 5 = 0 ∧ m 4 5 = 0 ∧ m 0 4 = 0 ∧ g 0 = 3 ∧ f 4 = 3 := by omega
  have ux (i : I) (hi : 1 ≤ i.val ∧ i.val ≤ 3) :
      m i 0 + m i 5 ≤ 1 ∧ m i 4 + m i 5 ≤ 1 := by
    obtain ⟨a,b,c⟩ := (show ∀ i : I, 1 ≤ i.val ∧ i.val ≤ 3 →
      i ≠ 5 ∧ i ≠ 0 ∧ i ≠ 4 by decide +kernel) i hi
    have H := bound i a
    have p := hu i b
    have q := hv i c
    have ht : left i = 1 ∧ right i = 1 := by
      exact (show ∀ i : I, 1 ≤ i.val ∧ i.val ≤ 3 → left i = 1 ∧ right i = 1 by decide +kernel) i hi
    rw [show left 0 = 1 from rfl,hs] at p
    rw [show right 4 = 1 from rfl,hs] at q
    have := hb i 5
    omega
  have z (i j : I) (hi : left i = 1 ∧ right i = 1) (hj : left j = 1 ∧ right j = 1)
      (hn : i ≠ j) : m i j + m i 5 + m j 5 ≤ 2 := by
    have := hz i j hn
    have := hb i 5
    have := hb j 5
    omega
  have h₁ := he 0 (by decide)
  have h₂ := he 1 (by decide)
  have h₃ := he 2 (by decide)
  have h₄ := he 3 (by decide)
  have h₅ := he 4 (by decide)
  have h₆ := hf 5
  have h₇ := hf₃ 5
  have h₈ := ux (1 : I) (by decide)
  have h₉ := ux (2 : I) (by decide)
  have h₁₀ := ux (3 : I) (by decide)
  have h₁₁ := z 1 2 (by decide) (by decide) (by decide)
  have h₁₂ := z 1 3 (by decide) (by decide) (by decide)
  have h₁₃ := z 2 3 (by decide) (by decide) (by decide)
  simp only [hl,hs 1 0,hs 2 0,hs 3 0,hs 4 0,hs 4 1,hs 4 2,hs 4 3,hs 5 0,hs 5 1,hs 5 2,
    hs 5 3,hs 2 1,hs 3 1,hs 3 2] at h₁ h₂ h₃ h₄ h₅ h₆ h₈ h₉ h₁₀
  have h₁₄ : left 0 = 1 ∧ left 1 = 1 ∧ left 2 = 1 ∧ left 3 = 1 ∧ left 4 = 0 ∧ left 5 = 0 := by decide
  have h₁₅ : right 0 = 0 ∧ right 1 = 1 ∧ right 2 = 1 ∧ right 3 = 1 ∧ right 4 = 1 := by decide
  omega

theorem eSum (e : I ≃ {z // z ∈ E}) (f : V → ℤ) :
    (∑ z ∈ E, f z) = ∑ i : I, f (e i).1 := by
  rw [e.sum_comp (fun z => f z.1), ← Finset.sum_attach]
  rfl

namespace Frame
variable (h : Frame r d)
include h

set_option maxHeartbeats 800000 in
theorem noThree (e : I ≃ {z // z ∈ E}) (hc : (A0 r X ∩ A0 r Y).card = 3)
    (he : ∀ i, flags r (e i).1 = patternE true i) : False := by
  let w := fun i => (e i).1
  let m := fun i j => r (w i) (w j)
  have mem (i) : w i ∈ E := (e i).2
  have ne (i j) (hne : i ≠ j) : w i ≠ w j := fun hij => hne (e.injective (Subtype.ext hij))
  have hl (i) : r X (w i) = left i := by
    have hh := congrArg Prod.fst (he i)
    have ht : ∀ i : I, (patternE true i).1 = decide (left i = 1) ∧ (left i = 0 ∨ left i = 1) :=
      by decide +kernel
    change decide (r X (w i) = 1) = _ at hh
    rw [(ht i).1,decide_eq_decide] at hh
    have := (ht i).2
    have := h.bit X (w i)
    omega
  have hr (i) : r Y (w i) = right i := by
    have hh := congrArg Prod.snd (he i)
    have ht : ∀ i : I, (patternE true i).2 = decide (right i = 1) ∧ (right i = 0 ∨ right i = 1) :=
      by decide +kernel
    change decide (r Y (w i) = 1) = _ at hh
    rw [(ht i).1,decide_eq_decide] at hh
    have := (ht i).2
    have := h.bit Y (w i)
    omega
  have sums (i) : ct r (w i) E = m i 0 + m i 1 + m i 2 + m i 3 + m i 4 + m i 5 := by
    rw [ct,eSum e]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,add_assoc]
    rfl
  have sx (i) : ct r (w i) (A0 r X) = m i 0 + m i 1 + m i 2 + m i 3 := by
    rw [ct,A0,Finset.sum_filter,eSum e]
    change (∑ j : I, if r X (w j) = 1 then m i j else 0) = _
    simp_rw [hl]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,add_assoc]
    change m i 0 + (m i 1 + (m i 2 + (m i 3 + ((0 : ℤ) + 0)))) = _
    simp
  have sy (i) : ct r (w i) (A0 r Y) = m i 1 + m i 2 + m i 3 + m i 4 := by
    rw [ct,A0,Finset.sum_filter,eSum e]
    change (∑ j : I, if r Y (w j) = 1 then m i j else 0) = _
    simp_rw [hr]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,add_assoc]
    change (0 : ℤ) + (m i 1 + (m i 2 + (m i 3 + (m i 4 + 0)))) = _
    simp
  refine combinatorial m (fun i => ct r (w i) (F r X)) (fun i => ct r (w i) (F r Y))
    (fun i j => ⟨h.nnr _ _,by have := h.bit (w i) (w j); unfold m; omega⟩)
    (fun i j => h.sym _ _) (fun i => h.loop _) ?_ ?_ ?_
    (fun _ => h.atmost inX _) (fun _ => h.atmost inY _)
    (h.shareF (mem 0) (ne 0 4 (by decide))) ?_ ?_ ?_
  · intro i hi
    rw [← sums,← hl,← hr,← h.sym (w i) X,← h.sym (w i) Y,← ctP]
    have hw : ∀ i : I, i ≠ 5 → left i = 1 ∨ right i = 1 := by decide +kernel
    rcases hw i hi with hx|hy
    · exact h.tightE hc inX (Finset.mem_filter.mpr ⟨mem i,(hl i).trans hx⟩)
    · exact h.tightE hc inY (Finset.mem_filter.mpr ⟨mem i,(hr i).trans hy⟩)
  · intro i
    have H := h.chargeE inX (mem i)
    rw [sx,hl,h.noSpend hc inX (mem i),add_zero] at H
    exact H
  · intro i
    have H := h.chargeE inY (mem i)
    rw [sy,hr,h.noSpend hc inY (mem i),add_zero] at H
    exact H
  · intro i hi
    rw [← hl,← hl]
    exact h.shared (mem 0) (ne 0 i (Ne.symm hi)) inX inY
  · intro i hi
    rw [← hr,← hr]
    exact h.shared (mem 4) (ne 4 i (Ne.symm hi)) inY inX
  · intro i j hij
    rw [← hl,← hl,← hr,← hr]
    exact h.sz (mem i) (ne i j hij) (mem 5)

theorem pairs :
    ∃ e : I ≃ {z // z ∈ E}, (A0 r X ∩ A0 r Y).card = 2 ∧
      ∀ i, flags r (e i).1 = patternE false i := by
  obtain ⟨b,e,hc,he⟩ := h.layoutE
  cases b
  · exact ⟨e,hc,he⟩
  · exact False.elim (h.noThree e hc he)

end Frame

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles
