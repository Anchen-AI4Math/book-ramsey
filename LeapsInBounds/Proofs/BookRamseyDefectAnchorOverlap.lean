module
public import LeapsInBounds.Proofs.BookRamseyDefectAnchorBudget
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


variable {r d : Mat} {x y z : V}

theorem fxsub (x : V) : F r x ⊆ S := Finset.filter_subset _ _

namespace Frame
variable (h : Frame r d)
include h

theorem capacity (hx : x ∈ E) (hn : x ≠ y) (W : Finset V) :
    2 * r x y + ct r x W + ct r y W ≤ 4 + card W := by
  have H := h.pair x y hn
  rw [(commE x hx y).1] at H
  have D := h.nn x y
  have C : (∑ z ∈ W, (r x z + r y z - 1)) ≤ dot r x y := by
    refine le_trans (Finset.sum_le_sum (g := fun z => r x z * r y z) ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W)
        (fun _ _ _ => mul_nonneg (h.nnr _ _) (h.nnr _ _)))
    intro z _
    rcases h.bit x z with a|a <;> rcases h.bit y z with b|b <;> rw [a,b] <;> decide
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at C
  unfold ct card
  omega

theorem shareF (hx : x ∈ E) (hn : x ≠ y) :
    2 * r x y + ct r x (F r X) + ct r y (F r X) + ct r x (F r Y) + ct r y (F r Y) ≤ 10 := by
  have H := h.capacity hx hn (F r X ∪ F r Y)
  have he (s : V) : ct r s (F r X ∪ F r Y) = ct r s (F r X) + ct r s (F r Y) :=
    Finset.sum_union h.disjointF
  have hc : card (F r X ∪ F r Y) = 6 := by
    have Hx := h.three inX
    have Hy := h.three inY
    unfold card at *
    rw [Finset.card_union_of_disjoint h.disjointF]
    omega
  rw [he,he,hc] at H
  omega

theorem shared (hx : x ∈ E) (hn : x ≠ y) {u v} (hu : u ∈ P) (hv : v ∈ P) :
    2 * r x y + r u x + r u y + ct r x (F r v) + ct r y (F r v) ≤ 8 := by
  have H := h.capacity hx hn (insert u (F r v))
  have ne : u ∉ F r v := fun h' => Finset.disjoint_left.mp ps hu (fxsub _ h')
  have he (s : V) : ct r s (insert u (F r v)) = r u s + ct r s (F r v) := by
    rw [ct,Finset.sum_insert ne,h.sym s u]; rfl
  have hc : card (insert u (F r v)) = 4 := by
    have H₁ := h.three hv
    unfold card at *
    rw [Finset.card_insert_of_notMem ne]
    omega
  rw [he,he,hc] at H
  omega

theorem sz (hx : x ∈ E) (hn : x ≠ y) (hz : z ∈ E) :
    2 * r x y + r X x + r X y + r Y x + r Y y + r x z + r y z ≤ 7 := by
  have H := h.capacity hx hn (insert z P)
  have ne : z ∉ P := Finset.disjoint_left.mp ep hz
  have he (s : V) : ct r s (insert z P) = r s z + r X s + r Y s := by
    rw [ct,Finset.sum_insert ne]
    change r s z + ct r s P = _
    rw [ctP,h.sym s X,h.sym s Y];omega
  have hc : card (insert z P) = 3 := by
    rw [card,Finset.card_insert_of_notMem ne]; decide +kernel
  rw [he,he,hc] at H
  omega

theorem atmost (hx : x ∈ P) (z : V) : ct r z (F r x) ≤ 3 := by
  rw [← h.cardFilter, ← h.three hx]
  unfold card
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles
