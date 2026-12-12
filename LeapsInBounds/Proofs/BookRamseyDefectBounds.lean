module
public import LeapsInBounds.Proofs.BookRamseyDefectSides
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {r d : Mat}

variable {a b : Finset V} {x y : V}
theorem ne_blocks (hx : x ∈ block r a) (hy : y ∈ block r b) (hn : a ≠ b) : x ≠ y :=
  fun he => hn ((label hx).symm.trans ((congrArg (pin r) he).trans (label hy)))

theorem different (ha : Side a) (hx : x ∈ block r a) (hy : y ∈ block r (flipSide a)) : x ≠ y :=
  ne_blocks hx hy ha.ne

theorem one_nn (x y : V) : 0 ≤ one x y := by unfold one; split <;> decide

theorem lower {f : V → ℤ} (hf : ∀ z, 0 ≤ f z) (hs : a ⊆ S) :
    (∑ z ∈ a, f z) ≤ ∑ z ∈ S, f z :=
  Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hf _)

theorem block_sub : block r a ⊆ S := Finset.filter_subset _ _

namespace Model
variable (h : Model r d)
include h

theorem nonneg (x : V) (a : Finset V) : 0 ≤ ct r x a :=
  Finset.sum_nonneg (fun _ _ => h.nnr _ _)

theorem bound (x : V) (a : Finset V) : ct r x a ≤ card a := by
  rw [← h.cardFilter]
  unfold card
  exact_mod_cast Finset.card_filter_le _ _

theorem each (x : V) (a : Finset V) (he : ct r x a = card a) :
    ∀ y ∈ a, r x y = 1 :=
  all_eq_of_sum (fun y _ => by have := h.bit x y; omega) (by rw [mul_one]; exact he)

theorem sum_dot (x) (a : Finset V) :
    (∑ i ∈ a, dot r x i) = ∑ z ∈ S, r x z * ct r z a := by
  unfold dot ct
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h.sym i z]

theorem self_dot (x) : dot r x x = ct r x S := by
  exact Finset.sum_congr rfl fun z _ => by rcases h.bit x z with he|he <;> simp [he]

theorem pair_size {i j} (hi : i ∈ E) (hj : j ∈ E) (hn : i ≠ j) :
    card (block r {i,j}) = dot r i j := by
  have ha : Side {i,j} :=
    ⟨fun z hz => by simp only [Finset.mem_insert,Finset.mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption,
      by rw [card, Finset.card_pair hn]; decide⟩
  rw [card, block, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hf : pin r z = {i,j} ↔ r i z = 1 ∧ r j z = 1 := by
    rw [h.sym i z,h.sym j z]
    constructor
    · intro he
      exact ⟨(Finset.mem_filter.mp (show i ∈ pin r z by simp [he])).2,
        (Finset.mem_filter.mp (show j ∈ pin r z by simp [he])).2⟩
    · rintro ⟨h₁,h₂⟩
      exact (subset_eq ha (h.side hz) (fun w hw => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hw
        rcases hw with rfl|rfl
        · exact Finset.mem_filter.mpr ⟨hi,h₁⟩
        · exact Finset.mem_filter.mpr ⟨hj,h₂⟩)).symm
  rw [if_congr hf rfl rfl]
  rcases h.bit i z with e|e <;> rcases h.bit j z with f|f <;> simp [e,f]

theorem sizes (ha : Side a) : 1 ≤ card (block r a) ∧ card (block r a) ≤ 4 := by
  obtain ⟨i,j,hn,he⟩ := two ha
  have hi := ha.1 (show i ∈ a by simp [he])
  have hj := ha.1 (show j ∈ a by simp [he])
  have hsum : (∑ k ∈ E, dot r i k) = 18 := by
    rw [h.sum_dot]
    have H := Finset.sum_congr (s₁ := S) rfl (fun z hz => congrArg (r i z * ·) (h.e z hz))
    rw [H, ← Finset.sum_mul]
    change ct r i S * 2 = 18
    rw [h.pop i hi]; decide
  have hu : (∑ k ∈ flipSide a, dot r i k) ≤ 8 := by
    have H := Finset.sum_le_sum (s := flipSide a) (fun k hk =>
      h.ee i hi k (ha.flip.1 hk) (fun hne => (Finset.mem_sdiff.mp hk).2 (by rw [← hne,he]; simp)))
    rw [sum_constZ,ha.flip.2] at H
    exact H
  have hcut := Finset.sum_sdiff ha.1 (f := dot r i)
  change (∑ k ∈ flipSide a, dot r i k) + (∑ k ∈ a, dot r i k) = _ at hcut
  conv_lhs at hcut => rhs; rw [he, Finset.sum_insert (by simp [hn]),Finset.sum_singleton,h.self_dot,h.pop i hi]
  rw [he,h.pair_size hi hj hn]
  have := h.ee i hi j hj hn
  omega

theorem opp (ha : Side a) (hx : x ∈ block r a) :
    ct r x (block r (flipSide a)) = 2 + ct r x (block r a) := by
  have H := h.count ha (member hx)
  rw [← h.meet_pin ha, label hx,Finset.inter_self,ha.2] at H
  omega

theorem cap (hx : x ∈ S) (hy : y ∈ S) (hn : x ≠ y) :
    dot r x y + card (pin r x ∩ pin r y) + 2*r x y ≤ 4 := by
  have := h.ss x hx y hy hn
  have := h.nn x y
  have := one_nn x y
  omega

theorem product_bound (x y) (hs : a ⊆ S) :
    ct r x a + ct r y a - card a ≤ dot r x y := by
  have H := Finset.sum_le_sum (s := a) (f := fun z => r x z + r y z - 1)
    (g := fun z => r x z * r y z) (fun z _ => by
      rcases h.bit x z with e|e <;> rcases h.bit y z with f|f <;> rw [e,f] <;> decide)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_constZ,mul_one] at H
  exact H.trans (lower (fun _ => mul_nonneg (h.nnr _ _) (h.nnr _ _)) hs)

theorem zero (ha : Side a) (hx : x ∈ block r a) :
    ct r x (block r a) = 0 := by
  refine Finset.sum_eq_zero fun y hy => ?_
  by_cases hn : x = y
  · subst y; exact h.loop x
  by_contra hne
  have hxy := (h.bit x y).resolve_left hne
  have H := h.cap (member hx) (member hy) hn
  rw [label hx,label hy,Finset.inter_self,ha.2] at H
  have h₁ : r x y ≤ ct r x (block r a) :=
    Finset.single_le_sum (fun _ _ => h.nnr _ _) hy
  have h₂ : r y x ≤ ct r y (block r a) :=
    Finset.single_le_sum (fun _ _ => h.nnr _ _) hx
  rw [h.sym y x] at h₂
  have := h.opp ha hx
  have := h.opp ha hy
  have := (h.sizes ha.flip).2
  have := h.product_bound x y (block_sub (r := r) (a := flipSide a))
  omega

theorem opp2 (ha : Side a) (hx : x ∈ block r a) :
    ct r x (block r (flipSide a)) = 2 := by rw [h.opp ha hx,h.zero ha hx]; decide

end Model
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles
