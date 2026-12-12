module
public import LeapsInBounds.Proofs.BookRamseyDefectBounds
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {r d : Mat}

variable {a b : Finset V} {x y : V}

def Trans (a b : Finset V) := a ≠ b ∧ a ≠ flipSide b
theorem Trans.rev (ht : Trans a b) (ha : Side a) (_hb : Side b) : Trans b a := by
  exact ⟨ht.1.symm,fun he => ht.2 (by rw [he,ha.twice])⟩

theorem Trans.other (ht : Trans a b) (hb : Side b) : Trans a (flipSide b) := by
  exact ⟨ht.2,by rw [hb.twice]; exact ht.1⟩

theorem Trans.meet1 (ht : Trans a b) (ha : Side a) (hb : Side b) : card (a ∩ b) = 1 := by
  rw [meet ha hb,if_neg ht.1,if_neg ht.2]
  decide

theorem same_one (x y) : one x y = if color y = color x then 1 else 0 := by
  unfold one; by_cases e : color x = color y
  · simp [e]
  · simp [e,Ne.symm e]

namespace Model
variable (h : Model r d)
include h

theorem cross (ha : Side a) (hb : Side b) (ht : Trans a b) (hx : x ∈ block r a) :
    ct r x (block r b) = ct r x (block r (flipSide b)) := by
  have H := h.count hb (member hx)
  rw [← h.meet_pin hb,label hx,ht.meet1 ha hb] at H
  omega

theorem sum_opp (ha : Side a) (hx : x ∈ block r a) :
    4 ≤ ∑ y ∈ block r (flipSide a), dot r x y := by
  rw [h.sum_dot]
  have H := Finset.sum_le_sum (s := S)
    (f := fun z => r x z - if pin r z = flipSide a then r x z else 0)
    (g := fun z => r x z * ct r z (block r (flipSide a))) (fun z hz => by
      by_cases he : pin r z = flipSide a
      · rw [if_pos he,sub_self]
        exact mul_nonneg (h.nnr _ _) (h.nonneg _ _)
      rw [if_neg he,sub_zero]
      rcases h.bit x z with h0|h1
      · rw [h0,zero_mul]
      rw [h1,one_mul]
      have hz₁ : 1 ≤ ct r z (block r a) := by
        have H : r z x ≤ ct r z (block r a) := Finset.single_le_sum (fun _ _ => h.nnr _ _) hx
        rw [h.sym z x,h1] at H
        exact H
      have hne : pin r z ≠ a := by
        intro hef
        have := h.zero ha (Finset.mem_filter.mpr ⟨hz,hef⟩)
        omega
      rw [← h.cross (h.side hz) ha ⟨hne,he⟩ (own r hz)]
      exact hz₁)
  rw [Finset.sum_sub_distrib,← Finset.sum_filter] at H
  change ct r x S - ct r x (block r (flipSide a)) ≤ _ at H
  rw [h.s x (member hx),h.opp2 ha hx] at H
  exact H

theorem self_color (ha : Side a) (hx : x ∈ block r a) :
    1 ≤ ∑ y ∈ block r (flipSide a), one x y := by
  have H : (∑ y ∈ block r a, one x y) = ∑ y ∈ block r (flipSide a), one x y := by
    simp_rw [same_one]; exact h.sameColor ha (color x)
  rw [← H]
  have hl := Finset.single_le_sum (f := one x) (fun y _ => one_nn _ _) hx
  simpa [one] using hl

theorem ge3 (ha : Side a) : 3 ≤ card (block r a) := by
  have hc := (h.sizes ha).1
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (block r a).card by unfold card at hc; omega)
  have hs (y) (hy : y ∈ block r (flipSide a)) : dot r x y + 2*r x y + one x y ≤ 4 := by
    have H := h.ss x (member hx) y (member hy) (different ha hx hy)
    have := h.nn x y
    unfold card at H
    omega
  have H := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,sum_constZ,← h.sameCard ha] at H
  have HL := h.sum_opp ha hx
  have HO := h.self_color ha hx
  have HR := h.opp2 ha hx
  unfold ct at HR
  omega

theorem triple (ha : Side a) : card (block r a) = 3 := by
  obtain ⟨i,j,hn,he⟩ := two ha
  have hi := ha.1 (show i ∈ a by simp [he])
  have hj := ha.1 (show j ∈ a by simp [he])
  have hsum : (∑ k ∈ E, dot r i k) = 18 := by
    rw [h.sum_dot]
    have H := Finset.sum_congr (s₁ := S) rfl (fun z hz => congrArg (r i z * ·) (h.e z hz))
    rw [H, ← Finset.sum_mul]
    change ct r i S * 2 = 18
    rw [h.pop i hi]; decide
  have hu : 6 ≤ ∑ k ∈ flipSide a, dot r i k := by
    have H := Finset.sum_le_sum (s := flipSide a) (f := fun _ => (3:ℤ)) (g := dot r i)
      (fun k hk => by
        have hn' : i ≠ k := fun hne => (Finset.mem_sdiff.mp hk).2 (by rw [← hne,he]; simp)
        rw [← h.pair_size hi (ha.flip.1 hk) hn']
        apply h.ge3
        refine ⟨?_,by rw [card,Finset.card_pair hn']; decide⟩
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        exact hu.elim (fun h => h.symm ▸ hi) (fun h => h.symm ▸ ha.flip.1 hk))
    rw [sum_constZ,ha.flip.2] at H
    exact H
  have hcut := Finset.sum_sdiff ha.1 (f := dot r i)
  change (∑ k ∈ flipSide a, dot r i k) + (∑ k ∈ a, dot r i k) = _ at hcut
  conv_lhs at hcut => rhs; rw [he, Finset.sum_insert (by simp [hn]),Finset.sum_singleton,h.self_dot,h.pop i hi]
  have := h.ge3 ha
  rw [he,h.pair_size hi hj hn] at this ⊢
  omega

end Model
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles
