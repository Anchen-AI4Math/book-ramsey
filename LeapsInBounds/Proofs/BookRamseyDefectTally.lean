module
public import LeapsInBounds.Proofs.BookRamseyDefectUniform
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {r d : Mat}

variable {a b : Finset V} {x y : V}

def tally (d : Mat) (x y : V) := d x y + one x y

theorem in_iff (hx : x ∈ S) : x ∈ block r a ↔ pin r x = a :=
  ⟨fun h => label h,fun he => Finset.mem_filter.mpr ⟨hx,he⟩⟩

theorem of_other (ha : Side a) (hb : Side b) : a = flipSide b ↔ b = flipSide a := by
  constructor <;> intro he
  · rw [he,hb.twice]
  · rw [he,ha.twice]

namespace Model
variable (h : Model r d)
include h

theorem profile (hb : Side b) (hx : x ∈ S) :
    ct r x (block r b) = 1 - (if pin r x = b then 1 else 0) +
      (if pin r x = flipSide b then 1 else 0) := by
  let f := fun z => (1:ℤ) - (if pin r z = b then 1 else 0) +
      (if pin r z = flipSide b then 1 else 0)
  have hu (z) (hz : z ∈ S) : ct r z (block r b) ≤ f z := by
    unfold f
    by_cases he : pin r z = b
    · rw [he,if_pos rfl,if_neg hb.ne,h.zero hb ((in_iff hz).mpr he)]
      decide
    rw [if_neg he]
    by_cases hf : pin r z = flipSide b
    · have H := h.opp2 hb.flip ((in_iff hz).mpr hf)
      rw [hb.twice] at H
      rw [if_pos hf,H]; decide
    rw [if_neg hf]
    exact h.atMostOne (h.side hz) hb ⟨he,hf⟩ (own r hz)
  have he : (∑ z ∈ S, ct r z (block r b)) = 18 := by
    unfold ct
    rw [Finset.sum_comm]
    have H (i) (hi : i ∈ block r b) : (∑ z ∈ S, r z i) = 6 :=
      (Finset.sum_congr rfl (fun z _ => h.sym z i)).trans (h.s i (member hi))
    rw [sum_of_eq H,h.triple hb]; decide
  have hf : (∑ z ∈ S, f z) = 18 := by
    unfold f
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_filter,← Finset.sum_filter]
    change (∑ _ ∈ S, (1:ℤ)) - (∑ _ ∈ block r b, (1:ℤ)) +
      (∑ _ ∈ block r (flipSide b), (1:ℤ)) = 18
    rw [sum_constZ,sum_constZ,sum_constZ,cardS,h.triple hb,h.triple hb.flip]
    decide
  by_contra hn
  have H := Finset.sum_lt_sum hu ⟨x,hx,lt_of_le_of_ne (hu x hx) hn⟩
  omega

theorem exactCross (_ha : Side a) (hb : Side b) (ht : Trans a b) (hx : x ∈ block r a) :
    ct r x (block r b) = 1 := by
  rw [h.profile hb (member hx),label hx,if_neg ht.1,if_neg ht.2]; decide

theorem moment (hb : Side b) (hx : x ∈ S) :
    (∑ y ∈ block r b, dot r x y) =
      6 - ct r x (block r b) + ct r x (block r (flipSide b)) := by
  rw [h.sum_dot]
  have H := Finset.sum_congr (s₁ := S) rfl
    (fun z hz => congrArg (r x z * ·) (h.profile hb hz))
  rw [H]
  simp only [mul_add,mul_sub,mul_one,mul_ite,mul_zero,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_filter]
  change ct r x S - ct r x (block r b) + ct r x (block r (flipSide b)) = _
  rw [h.s x hx]

theorem ledger (hb : Side b) (hx : x ∈ S) :
    (6 - ct r x (block r b) + ct r x (block r (flipSide b))) +
      3 * card (pin r x ∩ b) + 2 * ct r x (block r b) + ct (tally d) x (block r b) =
      12 + (if pin r x = b then 5 else 0) := by
  have hp (y) (hy : y ∈ block r b) :
      dot r x y + card (pin r x ∩ b) + 2*r x y + tally d x y =
      4 + (if y = x then 5 else 0) := by
    rw [← label hy,tally]
    by_cases he : y = x
    · subst y
      rw [h.self_dot,h.s x hx,Finset.inter_self,(h.side hx).2,h.loop,h.dn,one,if_pos rfl,if_pos rfl]
      decide
    rw [if_neg he]
    have H := h.ss x hx y (member hy) (Ne.symm he)
    omega
  have H := Finset.sum_congr rfl hp
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_constZ,h.triple hb] at H
  rw [h.moment hb hx, Finset.sum_ite_eq'] at H
  simp only [in_iff hx] at H
  unfold ct at *
  omega

theorem crossTally (hb : Side b) (hx : x ∈ S) (ht : Trans (pin r x) b) :
    ct (tally d) x (block r b) = 1 := by
  have H := h.ledger hb hx
  rw [ht.meet1 (h.side hx) hb, if_neg ht.1,
    h.exactCross (h.side hx) hb ht (own r hx),
    h.exactCross (h.side hx) hb.flip (ht.other hb) (own r hx)] at H
  omega

theorem ownTally (ha : Side a) (hx : x ∈ block r a) :
    ct (tally d) x (block r a) = 3 := by
  have H := h.ledger ha (member hx)
  rw [label hx,if_pos rfl,Finset.inter_self,ha.2,h.zero ha hx,h.opp2 ha hx] at H
  omega

theorem oppTally (ha : Side a) (hx : x ∈ block r a) :
    ct (tally d) x (block r (flipSide a)) = 4 := by
  have H := h.ledger ha.flip (member hx)
  rw [label hx,if_neg ha.ne,ha.twice,h.zero ha hx,h.opp2 ha hx,
    meet ha ha.flip,if_neg ha.ne,ha.twice,if_pos rfl] at H
  omega

end Model
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles
