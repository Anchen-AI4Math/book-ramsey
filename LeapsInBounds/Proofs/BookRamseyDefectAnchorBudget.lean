module
public import LeapsInBounds.Proofs.BookRamseyDefectTightRows
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


variable {r d : Mat} {x y z : V}

theorem ct_transfer (sym : ∀ i j, r i j = r j i) (s t : Finset V) :
    (∑ i ∈ s, ct r i t) = ∑ j ∈ t, ct r j s := by
  unfold ct
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => sym _ _

theorem commE : ∀ i ∈ E, ∀ j : V, common i j = 0 ∧ common j i = 0 := by
  decide +kernel

theorem common_sym : ∀ i j : V, common i j = common j i := by decide +kernel

namespace Frame
variable (h : Frame r d)
include h

theorem ds (i j) : d i j = d j i := by
  by_cases he : i = j
  · rw [he]
  have h₁ := h.pair i j he
  have h₂ := h.pair j i (Ne.symm he)
  have heq : dot r i j = dot r j i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [heq,h.sym i j,common_sym i j] at h₁
  omega

theorem chargeE (hx : x ∈ P) (hz : z ∈ E) :
    ct r z (A0 r x) + ct r z (F r x) + 2*r x z + d x z = 4 := by
  have hp := h.pair x z (fun h' => Finset.disjoint_right.mp ep hx (h'.symm ▸ hz))
  rw [h.counted hx,(commE z hz x).2,add_zero] at hp
  exact hp

theorem bill (hx : x ∈ P) :
    (∑ z ∈ A0 r x, ct r z E) + (∑ z ∈ F r x, ct r z E) + ct d x E = 16 := by
  have hs := Finset.sum_congr (s₁ := E) rfl fun z hz => h.chargeE hx hz
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ct_transfer h.sym,ct_transfer h.sym E (F r x),← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hs
  change _ + _ + 2*ct r x E + ct d x E = card E * _ at hs
  rw [h.pin4 hx,cardE] at hs
  omega

theorem outlay (hx : x ∈ P) :
    (∑ z ∈ A0 r x, ct r z E) ≤ 7 := by
  have hs := h.bill hx
  have hf := Finset.sum_le_sum (s := F r x) (fun z hz => (h.linked hx hz).1)
  have hn : 0 ≤ ct d x E := Finset.sum_nonneg fun _ _ => h.nn _ _
  rw [Finset.sum_const,nsmul_eq_mul] at hf
  change card (F r x) * _ ≤ _ at hf
  rw [h.three hx] at hf
  omega

theorem massP (hx : x ∈ P) :
    (∑ z ∈ A0 r x, ct r z P) = 4 + ((A0 r X ∩ A0 r Y).card : ℤ) := by
  have H (i j) :
      (∑ z ∈ A0 r i, r z j) = ((A0 r i ∩ A0 r j).card : ℤ) := by
    have heq : A0 r i ∩ A0 r j = (A0 r i).filter fun z => r j z = 1 := by
      ext z
      simp [A0]
      tauto
    rw [heq]
    change _ = card _
    rw [h.cardFilter]
    exact Finset.sum_congr rfl fun _ _ => h.sym _ _
  simp_rw [ctP, Finset.sum_add_distrib,H]
  simp only [P,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · rw [Finset.inter_self,cardA h inX]; norm_num
  · rw [Finset.inter_self,cardA h inY, Finset.inter_comm]; omega

theorem lowerE (hz : z ∈ E) : ct r z P ≤ ct r z E := by
  have H := h.cost z
  rw [valE z hz] at H
  omega

theorem tightE (hc : (A0 r X ∩ A0 r Y).card = 3) (hx : x ∈ P) (hz : z ∈ A0 r x) :
    ct r z E = ct r z P := by
  have hu := h.outlay hx
  have hp := h.massP hx
  by_contra hne
  have le (w) (hw : w ∈ A0 r x) := h.lowerE (Finset.mem_filter.mp hw).1
  have ht := Finset.sum_lt_sum le ⟨z,hz,lt_of_le_of_ne (le z hz) (Ne.symm hne)⟩
  omega

theorem noSpend (hc : (A0 r X ∩ A0 r Y).card = 3) (hx : x ∈ P) (hz : z ∈ E) :
    d x z = 0 := by
  have hs := h.spent x hx
  have he : ct d x P = d X Y := by
    rw [ctP]
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · rw [h.dz,zero_add]
    · rw [h.dz,add_zero,h.ds]
  have hi := h.inter
  have hd : d x z ≤ ct d x E := Finset.single_le_sum (fun _ _ => h.nn _ _) hz
  have := h.nn x z
  omega

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles
