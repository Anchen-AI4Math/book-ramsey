module
public import LeapsInBounds.Proofs.BookRamseyDefectAnchors
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


variable {r d : Mat} {x y z : V}

def F (r : Mat) (x : V) := S.filter fun z => r x z = 1
def A0 (r : Mat) (x : V) := E.filter fun z => r x z = 1
def tight (r : Mat) (x : V) := (F r x).filter fun z => common x z = 1

theorem ctP (z : V) : ct r z P = r z X + r z Y := by
  rw [ct,P,Finset.sum_insert (by decide),Finset.sum_singleton]

theorem szC : (Finset.univ : Finset C).card = 3 := by decide +kernel

theorem exactKey : ∀ x ∈ P, ∃ k : C, ∀ z ∈ S, common x z = 0 ↔ z ∈ hue k := by
  decide +kernel

theorem share : ∀ x ∈ P, ∀ z ∈ S, 0 ≤ common x z ∧ common x z ≤ 1 := by decide +kernel

theorem overlap : ∀ z ∈ S, 1 ≤ common X z + common Y z := by decide +kernel

namespace Frame
variable (h : Frame r d)
include h

theorem nnr (i j) : 0 ≤ r i j := by have := h.bit i j; omega

theorem cardFilter (x : V) (s : Finset V) :
    card (s.filter (fun i => r x i = 1)) = ct r x s := by
  rw [card,ct,Finset.card_filter,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rcases h.bit x i with hx|hx <;> simp [hx]

theorem xbounds : r X Y = 0 ∧ 4 ≤ ct r X E ∧ 4 ≤ ct r Y E ∧ ct r X E + ct r Y E ≤ 9 := by
  have hx := h.cost X
  have hy := h.cost Y
  have he := h.slot X inX Y xy
  rw [valP X inX,ctP,h.loop] at hx
  rw [valP Y inY,ctP,h.loop,h.sym Y X] at hy
  rw [valXY] at he
  have := h.nn X Y
  have := h.bit X Y
  omega

theorem lowP (hx : x ∈ P) :
    ct r x P = 0 ∧ 4 ≤ ct r x E ∧ ct r x E ≤ 5 ∧ 2 ≤ ct r x S := by
  have hw := h.deg x
  rw [partition,valP x hx] at hw
  change ct r x E + ct r x P + ct r x S = 9-2 at hw
  have := h.xbounds
  rw [ctP] at hw ⊢
  simp only [P,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · rw [h.loop] at hw ⊢; omega
  · rw [h.loop,h.sym Y X] at hw ⊢; omega

theorem linked (hx : x ∈ P) (hz : z ∈ F r x) :
    3 ≤ ct r z E ∧ ct r x E + ct r z E + common x z ≤ 8 := by
  obtain ⟨hs,he⟩ := Finset.mem_filter.mp hz
  have H := h.slot x hx z (fun h' => Finset.disjoint_left.mp ps hx (h'.symm ▸ hs))
  have hl : r z x ≤ ct r z P := Finset.single_le_sum (fun _ _ => h.nnr _ _) hx
  rw [h.sym z x, he] at hl
  have K := h.cost z
  rw [valS z hs] at K
  have := h.nn x z
  omega

theorem pin4 (hx : x ∈ P) : ct r x E = 4 := by
  have := h.lowP hx
  by_contra hn
  obtain ⟨k,hk⟩ := exactKey x hx
  have hs : F r x ⊆ (hue k).filter fun z => r x z = 1 := by
    intro z hz
    have W := h.linked hx hz
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hz
    have := share x hx z hs
    exact Finset.mem_filter.mpr ⟨(hk z hs).mp (by omega),he⟩
  have H : card (F r x) ≤ card ((hue k).filter fun z => r x z = 1) := by
    unfold card; exact_mod_cast Finset.card_le_card hs
  rw [F,h.cardFilter,h.cardFilter] at H
  have := h.edge x hx k
  omega

theorem three (hx : x ∈ P) : card (F r x) = 3 := by
  have hw := h.deg x
  rw [partition,valP x hx] at hw
  change ct r x E + ct r x P + ct r x S = 9-2 at hw
  rw [F,h.cardFilter]
  have := h.pin4 hx
  have := h.lowP hx
  omega

theorem hue1 (hx : x ∈ P) (k : C) : ct r x (hue k) = 1 := by
  have H := h.three hx
  rw [F,h.cardFilter,ct,channels] at H
  by_contra hn
  have hh := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => h.edge x hx i)
    ⟨k,Finset.mem_univ _,lt_of_le_of_ne (h.edge x hx k) hn⟩
  rw [Finset.sum_const,szC,nsmul_eq_mul] at hh
  unfold ct at hh
  omega

theorem splitF (hx : x ∈ P) :
    card (tight r x) = 2 ∧ ∃ z ∈ F r x, common x z = 0 := by
  obtain ⟨k,hk⟩ := exactKey x hx
  have he : (F r x).filter (fun z => common x z = 0) =
      (hue k).filter fun z => r x z = 1 := by
    ext z
    simp only [F,Finset.mem_filter]
    constructor
    · exact fun ⟨⟨hz,h₁⟩,h₂⟩ => ⟨(hk z hz).mp h₂,h₁⟩
    · rintro ⟨hc,hr⟩
      have hz := (Finset.mem_filter.mp hc).1
      exact ⟨⟨hz,hr⟩,(hk z hz).mpr hc⟩
  have hc : card ((F r x).filter (fun z => common x z = 0)) = 1 := by
    rw [he,h.cardFilter,h.hue1 hx]
  have hd : tight r x = (F r x) \ ((F r x).filter (fun z => common x z = 0)) := by
    ext z
    simp only [tight,Finset.mem_filter,Finset.mem_sdiff]
    by_cases hz : z ∈ F r x
    · have := share x hx z (Finset.mem_filter.mp hz).1
      simp only [hz, true_and]
      omega
    · simp [hz]
  have ht := h.three hx
  unfold card at hc ht ⊢
  rw [hd,Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < ((F r x).filter (fun z => common x z = 0)).card by omega)
  exact ⟨by omega,z,Finset.mem_filter.mp hz⟩

theorem disjointF : Disjoint (F r X) (F r Y) := by
  refine Finset.disjoint_left.mpr fun z hx hy => ?_
  have h₁ := h.linked inX hx
  have h₂ := h.linked inY hy
  have he := h.cost z
  obtain ⟨hz,hx'⟩ := Finset.mem_filter.mp hx
  have hy' := (Finset.mem_filter.mp hy).2
  rw [valS z hz,ctP,h.sym z X,h.sym z Y,hx',hy'] at he
  have := h.pin4 inX
  have := h.pin4 inY
  have := overlap z hz
  omega

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles
