module
public import LeapsInBounds.Proofs.BookRamseyDefectTrBag
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


def bareBag (k : Form) (c : Pivot) :=
  (List.range 128).filter fun m => decide (2 ≤ pop7 m) &&
    profileCap k c m 0 && profileCap k c m 1 && profileCap k c m 2

theorem cardBand : ∀ i ∈ P, card (band i) = 4 := by decide +kernel

theorem bare_lt : ∀ m : Fin 1024, (∀ i : Pivot, stamp m.val (7+i.val) = 0) →
    m.val < 128 := by decide +kernel

variable {r d : Mat} {k : Form}
namespace Layout
variable (s : Layout r k) (h : Frame r d)
include h

theorem uncovered (c : Pivot) : ∃ x, s.tagged x c ∧ ∀ i, r x (s.pv i) = 0 := by
  by_contra! hn
  have hl (x) (hx : x ∈ band (s.pv c)) : (1 : ℤ) ≤ ∑ i, r x (s.pv i) := by
    obtain ⟨i,hi⟩ := hn x hx
    rw [← (h.bit x (s.pv i)).resolve_left hi]
    exact Finset.single_le_sum (fun _ _ => h.nnr _ _) (Finset.mem_univ _)
  have H := Finset.sum_le_sum hl
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_comm] at H
  have hu (i) : (∑ x ∈ band (s.pv c), r x (s.pv i)) ≤ 1 := by
    simp_rw [h.sym _ (s.pv i)]
    exact h.one_band (s.pm i) (s.pm c)
  have hp := H.trans (Finset.sum_le_sum fun i _ => hu i)
  have ht := cardBand _ (s.pm c)
  unfold card at ht
  rw [ht] at hp
  exact (show ¬(4 : ℤ) ≤ ∑ _i : Pivot, (1 : ℤ) by decide +kernel) hp

theorem bare (c : Pivot) : ∃ m ∈ bareBag k c, ∃ x, s.reads x (decode m c) := by
  obtain ⟨x,hx,h0⟩ := s.uncovered h c
  obtain ⟨m,hm,hh⟩ := s.encoded h hx
  have hl : m < 128 := by
    refine bare_lt ⟨m,hm⟩ fun i => ?_
    exact (congrArg (fun v : Trace => v.p i) hh.2).symm.trans (h0 i)
  have hs := s.enough h hh
  rw [← popPmask] at hs
  have he : 2 ≤ pop7 m := by
    have hz : (pop7 m : ℤ) = ∑ z, (decode m c).e z := pop7eq m
    omega
  have hv (j) : profileCap k c m j = true := by
    have H := s.pivotCap h hh j
    have hj : (pop7 (m &&& rowMask k j) : ℤ) = ∑ z, (decode m c).e z * contact k z j := popErow _ _ _
    rw [← hj] at H
    simp only [profileCap,decide_eq_true_eq]
    change _ + 2 * stamp m (7+j.val) + (1-spike c j) ≤ 4 at H
    unfold stamp spike at H
    split_ifs at H ⊢ <;> omega
  exact ⟨m,List.mem_filter.mpr ⟨List.mem_range.mpr hl,by simp [he,hv]⟩,x,hh⟩

end Layout
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
