module
public import LeapsInBounds.Proofs.BookRamseyDefectTrMany
public import LeapsInBounds.Proofs.BookRamseyDefectTrTint
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort
open LeapsInBounds.Proofs.IncidenceCuts
open Duel
variable {r d : Mat} {k : Form} {t : Block} (s : Layout r k) (h : Frame r d)

include h in
theorem tintCut (ht : Tinted r) (L : Finset ℕ) (z : Slot) (c : Pivot) {a : ℕ}
    (ok : Good L a ∧
      3 < (∑ n ∈ L, if (read n).c = c then (read n).e z else 0) +
      ∑ i, contact k z i * (1 - spike c i)) : Cut (present s) a 0 := by
  intro hs
  have hu := ht _ (s.em z) _ (s.pm c)
  have hl := charge s ok.1 hs
    (fun x => if x ∈ band (s.pv c) then r (s.ex z) x else 0)
    (fun w => if w.c = c then w.e z else 0)
    (fun x _ => by split; exact h.nnr _ _; exact le_rfl) (by
      intro x w hw
      have he : x ∈ band (s.pv c) ↔ w.c = c := by
        refine ⟨fun hm => ?_,fun eq => eq ▸ hw.1⟩
        have hx := s.colCommon hw.1 (show s.tagged x c from hm)
        have heq : ∀ x ∈ S, common x x = 1 := by decide +kernel
        rw [heq _ (bandSing hm),spike] at hx
        split at hx <;> first | assumption | contradiction
      have hz : w.e z = r x (s.ex z) := congrArg (fun t : Trace => t.e z) hw.2.symm
      simp only [he,hz,h.sym x (s.ex z)])
  have ee : S.filter (fun x => x ∈ band (s.pv c)) = band (s.pv c) := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right,fun hx => ⟨bandSing hx,hx⟩⟩
  conv_rhs at hl => rw [← Finset.sum_filter,ee]
  rw [s.sumP] at hu
  simp only [s.rev h,spike,s.pi.eq_iff] at hu
  apply ok.2.not_ge
  exact le_trans (add_le_add_left hl _) hu

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort
