module
public import LeapsInBounds.Proofs.BookRamseyDefectTriples
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {r d : Mat}

variable {a b : Finset V} {x y z : V}

theorem no_mem (hx : x ∈ block r a) (hne : a ≠ b) : x ∉ block r b :=
  fun hy => ne_blocks hx hy hne rfl

theorem trans_flip (ha : Side a) (hb : Side b) (ht : Trans a b) :
    flipSide a ≠ flipSide b :=
  fun h => ht.1 (by rw [← ha.twice,h,hb.twice])

namespace Model
variable (h : Model r d)
include h

theorem missing (ha : Side a) (hx : x ∈ block r a) :
    ∃ t ∈ block r (flipSide a), r x t = 0 ∧
      ∀ w ∈ block r (flipSide a), r x w = 0 → w = t := by
  let f := (block r (flipSide a)).filter fun z => r x z = 1
  have he : card f = 2 := (h.cardFilter _ _).trans (h.opp2 ha hx)
  have hb := h.triple ha.flip
  have h1 : (block r (flipSide a) \ f).card = 1 := by
    rw [Finset.card_sdiff_of_subset (show f ⊆ block r (flipSide a) from Finset.filter_subset _ _)]
    unfold card at he hb
    omega
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp h1
  have H := Finset.mem_sdiff.mp (show t ∈ block r (flipSide a) \ f by simp [ht])
  refine ⟨t,H.1,(h.bit x t).resolve_right (fun h1 => H.2 (Finset.mem_filter.mpr ⟨H.1,h1⟩)),?_⟩
  intro w hw h0
  have hmem : w ∈ block r (flipSide a) \ f :=
    Finset.mem_sdiff.mpr ⟨hw,fun hf => by have := (Finset.mem_filter.mp hf).2; omega⟩
  simpa [ht] using hmem

theorem one_more (x y) (hs : a ⊆ S) (hz : z ∈ S) (hn : z ∉ a) :
    r x z * r y z + (ct r x a + ct r y a - card a) ≤ dot r x y := by
  let f := fun i => r x i * r y i
  have H := lower (f := f) (fun _ => mul_nonneg (h.nnr _ _) (h.nnr _ _))
    (Finset.insert_subset hz hs)
  rw [Finset.sum_insert hn] at H
  refine le_trans (add_le_add le_rfl ?_) H
  have K := Finset.sum_le_sum (s := a) (f := fun z => r x z + r y z - 1)
    (g := f) (fun z _ => by
      unfold f
      rcases h.bit x z with e|e <;> rcases h.bit y z with f|f <;> rw [e,f] <;> decide)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_constZ,mul_one] at K
  exact K

theorem two_more (x y) (hs : a ⊆ S) (hz : z ∈ S) (hn : z ∉ a) {w}
    (hw : w ∈ S) (hm : w ∉ a) (hne : z ≠ w) :
    r x z * r y z + (r x w + r y w + ct r x a + ct r y a - (1 + card a)) ≤ dot r x y := by
  have H := h.one_more x y (Finset.insert_subset hw hs) hz (by simp [hne,hn])
  rw [ct,ct,card,Finset.card_insert_of_notMem hm,Finset.sum_insert hm,
    Finset.sum_insert hm] at H
  unfold card ct
  omega

theorem unique (ha : Side a) (hb : Side b) (ht : Trans a b) (hx : x ∈ block r a)
    (hy : y ∈ block r b) (he : r x y = 1) :
    dot r x y ≤ 1 := by
  have H := h.cap (member hx) (member hy) (ne_blocks hx hy ht.1)
  rw [label hx,label hy,ht.meet1 ha hb,he] at H
  omega

theorem atMostOne (ha : Side a) (hb : Side b) (ht : Trans a b) (hx : x ∈ block r a) :
    ct r x (block r b) ≤ 1 := by
  by_contra! hge
  have hg := h.cross ha hb ht hx
  obtain ⟨t,ht',h0,honly⟩ := h.missing ha hx
  have hit (y) (hy : y ∈ block r b) (he : r x y = 1) : r y t = 1 := by
    have hl : 1 ≤ ct r y (block r a) := by
      have H : r y x ≤ ct r y (block r a) := Finset.single_le_sum (fun _ _ => h.nnr _ _) hx
      rw [h.sym y x,he] at H
      exact H
    obtain ⟨w,hw,hw'⟩ := h.pick (show 0 < ct r y (block r (flipSide a)) by
      rw [← h.cross hb ha (ht.rev ha hb) hy]; omega)
    have H := h.one_more x y (block_sub (a := flipSide b) (r := r)) (member hw)
      (no_mem hw (trans_flip ha hb ht))
    rw [hw',h.opp2 hb hy,h.triple hb.flip] at H
    have := h.unique ha hb ht hx hy he
    have := h.bit x w
    have heq := honly w hw (by omega)
    exact heq ▸ hw'
  rw [← h.cardFilter,card] at hge
  obtain ⟨y,hy,z,hz,hne⟩ := Finset.one_lt_card.mp (show 1 < ((block r b).filter (fun y => r x y = 1)).card by omega)
  obtain ⟨hy,hey⟩ := Finset.mem_filter.mp hy
  obtain ⟨hz,hez⟩ := Finset.mem_filter.mp hz
  have H := h.two_more y z (block_sub (a := flipSide b) (r := r))
    (member hx) (no_mem hx ht.2) (member ht') (no_mem ht' (trans_flip ha hb ht))
    (different ha hx ht')
  rw [h.sym y x,h.sym z x,hey,hez,hit y hy hey,hit z hz hez,
      h.opp2 hb hy,h.opp2 hb hz,h.triple hb.flip] at H
  have W := h.cap (member hy) (member hz) hne
  rw [label hy,label hz,Finset.inter_self,hb.2] at W
  have := h.nnr y z
  omega

end Model
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles
