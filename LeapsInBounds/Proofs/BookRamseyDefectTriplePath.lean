module
public import LeapsInBounds.Proofs.BookRamseyDefectTripleBudget
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


variable {r : Mat} {a b c t : V}

def threePair (r : Mat) (a b c : V) :=
  jointOn r a b S + jointOn r b c S + jointOn r a c S

namespace Frame
variable (h : Frame r)
include h

theorem jp (a b z) (hz : z ∈ E) : r a z + r b z - 1 ≤ jointOn r a b E := by
  have h₁ : r a z * r b z ≤ jointOn r a b E :=
    Finset.single_le_sum (f := fun i => r a i * r b i)
      (fun _ _ => mul_nonneg (h.nn _ _) (h.nn _ _)) hz
  rcases h.bit a z with ha|ha <;> rcases h.bit b z with hb|hb <;>
    rw [ha,hb] at h₁ ⊢ <;> omega

theorem inc (a b c t : V) :
    ct r a S + ct r b S + ct r c S + ct r t S ≤ 15 + threePair r a b c +
      jointOn r a t S + jointOn r b t S + jointOn r c t S := by
  have ht (x y z w : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
      (hz : z = 0 ∨ z = 1) (hw : w = 0 ∨ w = 1) :
      x+y+z+w ≤ 1 + (x*y+y*z+x*z) + x*w + y*w + z*w := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;> decide
  have H := Finset.sum_le_sum (s := S) (fun i _ => ht _ _ _ _
    (h.bit a i) (h.bit b i) (h.bit c i) (h.bit t i))
  simp only [Finset.sum_add_distrib,Finset.sum_const,cardS,nsmul_eq_mul,mul_one] at H
  exact H

theorem triangle (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E)
    (hab : r a b = 1) (hbc : r b c = 1) : r a c = 0 := by
  by_contra hn
  have hac := (h.bit a c).resolve_left hn
  have cut {i j k} (hi : i ∈ E) (hj : j ∈ E) (hk : k ∈ E)
      (hij : r i j = 1) (hik : r i k = 1) (hjk : r j k = 1) :
      jointOn r i j S ≤ 0 := by
    have hp := h.tight hi hj (fun he => by rw [he,h.loop] at hij; omega)
    have := h.jp i j k hk
    unfold charge at hp
    omega
  have h₁ := cut ha hb hc hab hac hbc
  have h₂ := cut hb hc ha hbc ((h.sym b a).trans hab) ((h.sym c a).trans hac)
  have h₃ := cut ha hc hb hac hab ((h.sym c b).trans hbc)
  have h₄ (z) : jointOn r z T S = 0 := Finset.sum_eq_zero fun i hi => by rw [h.tj hi,mul_zero]
  have h₅ := h.inc a b c T
  have h₆ : 0 ≤ ct r T S := Finset.sum_nonneg fun _ _ => h.nn _ _
  rw [(h.empty ha).2,(h.empty hb).2,(h.empty hc).2,h₄,h₄,h₄,threePair] at h₅
  omega

theorem across (ha : a ∈ E) (ht : t ∈ S) :
    jointOn r a t E + jointOn r a t S + 2*r a t ≤ 4 := by
  have hp := h.pair a t (fun he => Finset.disjoint_left.mp es ha (he.symm ▸ ht))
  rw [jointOn,splitSum,h.sym t T,h.tj ht,mul_zero] at hp
  unfold jointOn
  omega

theorem noThree (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) (ht : t ∈ S)
    (hab : r a b = 1) (hbc : r b c = 1) (hac : a ≠ c)
    (hat : r a t = 1) (hbt : r b t = 1) (hct : r c t = 1) : False := by
  have h₁ := h.tight ha hb (fun he => by rw [he,h.loop] at hab; omega)
  have h₂ := h.tight hb hc (fun he => by rw [he,h.loop] at hbc; omega)
  have h₃ := h.tight ha hc hac
  unfold charge at h₁ h₂ h₃
  have he (i j) : 0 ≤ jointOn r i j E :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (h.nn _ _) (h.nn _ _)
  have cb := (h.sym c b).trans hbc
  have ba := (h.sym b a).trans hab
  have tb := (h.sym t b).trans hbt
  have h₄ : threePair r a b c ≤ 4 := by
    have := h.jp a c b hb
    have := h.nn a c
    have := he a b
    have := he b c
    unfold threePair
    omega
  have h₅ := h.across ha ht
  have h₆ := h.across hb ht
  have h₇ := h.across hc ht
  have h₈ := h.jp a t b hb
  have h₉ := h.jp c t b hb
  have hm : r b a*r t a + r b c*r t c ≤ jointOn r b t E := by
    have H := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => r b j * r t j)
      (show ({a,c} : Finset V) ⊆ E from Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hc))
      (fun _ _ _ => mul_nonneg (h.nn _ _) (h.nn _ _))
    rw [Finset.sum_insert (by simp [hac]),Finset.sum_singleton] at H
    exact H
  rw [ba,hbc,h.sym t a,h.sym t c,hat,hct] at hm
  have h₁₀ := h.inc a b c t
  rw [(h.empty ha).2,(h.empty hb).2,(h.empty hc).2] at h₁₀
  have := h.single ht
  omega

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor
