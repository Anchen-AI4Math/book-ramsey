module
public import LeapsInBounds.Proofs.BookRamseyDefectTrBag
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


variable {r d : Mat} {k : Form}
namespace Layout
variable (s : Layout r k) (h : Frame r d)
include h

theorem pickAt {i} (c : Pivot) (hw : ∃ x, s.tagged x c ∧ r (s.pv i) x = 1) :
    ∃ m ∈ bag k i c, ∃ x, s.reads x (decode m c) := by
  obtain ⟨x,hx,hp⟩ := hw
  obtain ⟨m,hm,hh⟩ := s.encoded h hx
  have hs := s.enough h hh
  rw [← popPmask] at hs
  have he : 2 + pop3 (m >>> 7) ≤ pop7 m := by
    have hz : (pop7 m : ℤ) = ∑ z, (decode m c).e z := pop7eq m
    omega
  have ht : m.testBit (7+i.val) = true := by
    have H := congrArg (fun v : Trace => v.p i) hh.2
    simp only [view,h.sym x (s.pv i),hp,decode,stamp] at H
    split at H <;> first | assumption | contradiction
  have hv (j) : profileCap k c m j = true := by
    have H := s.pivotCap h hh j
    have hj : (pop7 (m &&& rowMask k j) : ℤ) = ∑ z, (decode m c).e z * contact k z j := popErow _ _ _
    rw [← hj] at H
    simp only [profileCap,decide_eq_true_eq]
    change _ + 2 * stamp m (7+j.val) + (1-spike c j) ≤ 4 at H
    unfold stamp spike at H
    split_ifs at H ⊢ <;> omega
  exact ⟨m,List.mem_filter.mpr ⟨List.mem_range.mpr hm,by simp [eligible,ht,he,hv]⟩,x,hh⟩

theorem quorum (i c e : Pivot) (hc : c ≠ e) (hi : (∑ z, contact k z i) = 5) :
    (∃ m ∈ bag k i c, ∃ x, s.reads x (decode m c)) ∨
    (∃ m ∈ bag k i e, ∃ x, s.reads x (decode m e)) := by
  by_cases h₁ : ∃ x, s.tagged x c ∧ r (s.pv i) x = 1
  · exact Or.inl (s.pickAt h c h₁)
  by_cases h₂ : ∃ x, s.tagged x e ∧ r (s.pv i) x = 1
  · exact Or.inr (s.pickAt h e h₂)
  have hf : ∀ a b : Pivot, a ≠ b → ∃ f, ∀ w : Pivot, w ≠ a → w ≠ b → w = f :=
    by decide +kernel
  obtain ⟨f,hf⟩ := hf c e hc
  have he : ct r (s.pv i) (band (s.pv f)) = ct r (s.pv i) S := by
    refine Finset.sum_subset (fun _ hx => bandSing hx) ?_
    intro x hx hn
    refine (h.bit _ _).resolve_right fun hr => ?_
    obtain ⟨w,hw⟩ := s.tag hx
    have hne : w ≠ c := fun he => h₁ ⟨x,he ▸ hw,hr⟩
    have hne' : w ≠ e := fun he => h₂ ⟨x,he ▸ hw,hr⟩
    have hw' := hf w hne hne'
    subst w
    exact hn hw
  have hs := h.one_band (s.pm i) (s.pm f)
  rw [he] at hs
  have hp := (h.pivot (s.pm i)).2.2
  rw [ct,s.sumE] at hp
  simp_rw [s.inc] at hp
  omega

end Layout
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
