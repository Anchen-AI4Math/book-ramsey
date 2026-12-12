module
public import LeapsInBounds.Proofs.BookRamseyDefectTally
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {r d : Mat}

variable {a b : Finset V} {x y z : V}

def duo (r : Mat) (a : Finset V) := block r a ∪ block r (flipSide a)

theorem left (hx : x ∈ block r a) : x ∈ duo r a := Finset.mem_union_left _ hx
theorem right (hx : x ∈ block r (flipSide a)) : x ∈ duo r a := Finset.mem_union_right _ hx
theorem duo_sub : duo r a ⊆ S := Finset.union_subset block_sub block_sub
theorem apart (ha : Side a) : Disjoint (block r a) (block r (flipSide a)) :=
  Finset.disjoint_left.mpr fun _ hx hy => different ha hx hy rfl

theorem same_sum (hs : a ⊆ S) {k} (hz : color z = k) :
    ct one z a = card (a ∩ hue k) := by
  have he : a ∩ hue k = a.filter (fun t => color t = k) := by
    ext t
    simp only [hue, Finset.mem_filter,Finset.mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs h.1,h.2⟩⟩
  rw [he,card,Finset.card_filter,Nat.cast_sum,ct]
  exact Finset.sum_congr rfl fun t _ => by rw [same_one,hz]; split <;> simp

namespace Model
variable (h : Model r d)
include h

theorem six (ha : Side a) : card (duo r a) = 6 := by
  have h₁ := h.triple ha
  have h₂ := h.triple ha.flip
  unfold duo
  unfold card at *
  rw [Finset.card_union_of_disjoint (apart ha)]
  omega

theorem scant (ha : Side a) (hx : x ∈ duo r a) (hy : y ∈ duo r a)
    (hne : color x ≠ color y) (k : C) :
    card (block r a ∩ hue k) ≤ 1 ∧ card (block r (flipSide a) ∩ hue k) ≤ 1 := by
  have hw : ¬ hue k ⊆ duo r a := by
    intro hs
    have hd := h.six ha
    have hc := cardHue k
    have he := Finset.eq_of_subset_of_card_le hs (by unfold card at hd hc; omega)
    rw [← he] at hx hy
    exact hne ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  obtain ⟨z,hz,hn⟩ := Finset.not_subset.mp hw
  obtain ⟨hz,hk⟩ := Finset.mem_filter.mp hz
  have ht : Trans (pin r z) a := by
    exact ⟨fun he => hn (left ((in_iff hz).mpr he)),fun he => hn (right ((in_iff hz).mpr he))⟩
  have aux (b) (hb : Side b) (ht : Trans (pin r z) b) :
      card (block r b ∩ hue k) ≤ 1 := by
    rw [← same_sum block_sub hk,← h.crossTally hb hz ht]
    exact Finset.sum_le_sum fun w _ => le_add_of_nonneg_left (h.nn z w)
  exact ⟨aux a ha ht,aux _ ha.flip (ht.other ha)⟩

theorem five (hx : x ∈ S) : ct d x S = 5 := by
  rw [ct,channels]
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => h.charge x hx k)
  change (∑ i : C, ct d x (hue i)) = 5
  rw [H]
  exact (show ∀ j : C, (∑ i : C, if j = i then (1:ℤ) else 2) = 5 by decide +kernel) (color x)

theorem noOther (ha : Side a) (hx : x ∈ block r a) (hy : y ∈ block r (flipSide a))
    (hne : color x ≠ color y) (hz : z ∈ S) (hn : z ∉ duo r a) : d x z = 0 := by
  have H := lower (f := d x) (h.nn x) (Finset.insert_subset hz (duo_sub (r := r) (a := a)))
  rw [Finset.sum_insert hn] at H
  change d x z + ct d x (duo r a) ≤ ct d x S at H
  rw [h.five (member hx),duo,ct_union (apart ha)] at H
  have K := h.scant ha (left hx) (right hy) hne (color x)
  have hA := h.ownTally ha hx
  have hB := h.oppTally ha hx
  have hs (a : Finset V) (hs : a ⊆ S) :
      ct (tally d) x a = ct d x a + card (a ∩ hue (color x)) := by
    rw [← same_sum (z := x) hs rfl]
    exact Finset.sum_add_distrib
  rw [hs _ block_sub] at hA hB
  have := h.nn x z
  omega

theorem own_le (ha : Side a) (hx : x ∈ block r a) (hz : z ∈ block r a) : d x z ≤ 1 := by
  by_cases he : x = z
  · subst z; rw [h.dn]; decide
  have H := h.ss x (member hx) z (member hz) he
  rw [label hx,label hz,Finset.inter_self,ha.2] at H
  have W := h.product_bound x z (block_sub (r := r) (a := flipSide a))
  rw [h.opp2 ha hx,h.opp2 ha hz,h.triple ha.flip] at W
  have := h.nnr x z
  have := one_nn x z
  omega

theorem bonus (ha : Side a) (hx : x ∈ block r a) (hy : y ∈ block r (flipSide a)) :
    1 ≤ d x y + one x y := by
  by_cases he : color x = color y
  · rw [one,if_pos he]
    have := h.nn x y
    omega
  have H := h.charge x (member hx) (color y)
  rw [if_neg he] at H
  obtain ⟨K,L⟩ := h.scant ha (left hx) (right hy) he (color y)
  have hl : (∑ z ∈ block r a ∩ hue (color y), d x z) ≤ 1 := by
    have H := Finset.sum_le_sum (s := block r a ∩ hue (color y))
      (fun z hz => h.own_le ha hx (Finset.mem_inter.mp hz).1)
    rw [sum_constZ] at H
    omega
  have eq : (∑ z ∈ block r a ∩ hue (color y), d x z) + d x y = ct d x (hue (color y)) := by
    rw [add_comm,← Finset.sum_insert (fun hy' => different ha (Finset.mem_inter.mp hy').1 hy rfl)]
    refine Finset.sum_subset ?_ ?_
    · exact Finset.insert_subset (by simp [hue,member hy]) Finset.inter_subset_right
    intro z hz hn
    apply h.noOther ha hx hy he (Finset.mem_filter.mp hz).1
    intro hmem
    rcases Finset.mem_union.mp hmem with ha'|hb'
    · exact hn (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨ha',hz⟩))
    have hh := Finset.card_le_one.mp (show (block r (flipSide a) ∩ hue (color y)).card ≤ 1 by
      unfold card at L; omega) z (Finset.mem_inter.mpr ⟨hb',hz⟩) y
      (Finset.mem_inter.mpr ⟨hy,by simp [hue,member hy]⟩)
    exact hn (Finset.mem_insert.mpr (Or.inl hh))
  have := one_nn x y
  omega

theorem limit (ha : Side a) (hx : x ∈ block r a) (hy : y ∈ block r (flipSide a)) :
    dot r x y + 2*r x y ≤ 3 := by
  have H := h.ss x (member hx) y (member hy) (different ha hx hy)
  have := h.bonus ha hx hy
  unfold card at H
  omega

end Model
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles
