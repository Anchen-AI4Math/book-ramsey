module
public import LeapsInBounds.Proofs.BookRamseyDefectTrCert0
public import LeapsInBounds.Proofs.BookRamseyDefectTrCert1
public import LeapsInBounds.Proofs.BookRamseyDefectTrCert2
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


def remaining : List Form := [2,3,5,6,7,9,11,12,14,16,17,20,22,25]

theorem Model.retained {k : Form} {t : Block} (h : Model k t) : k ∈ remaining := by
  have H : ∀ k : Form, k ∈ remaining ∨ k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 8 ∨ k = 10 ∨ k = 13 ∨ k = 15 ∨ k = 18 ∨ k = 19 ∨ k = 21 ∨ k = 23 ∨ k = 24 ∨ k = 26 := by
    decide +kernel
  rcases H k with hk|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hk
  · exact (Form0.close h).elim
  · exact (Form1.close h).elim
  · exact (Form4.close h).elim
  · exact (Form8.close h).elim
  · exact (Form10.close h).elim
  · exact (Form13.close h).elim
  · exact (Form15.close h).elim
  · exact (Form18.close h).elim
  · exact (Form19.close h).elim
  · exact (Form21.close h).elim
  · exact (Form23.close h).elim
  · exact (Form24.close h).elim
  · exact (Form26.close h).elim

theorem Frame.refined {r d : Mat} (h : Frame r d) :
    ∃ k ∈ remaining, Nonempty (Layout r k) := by
  obtain ⟨k,⟨s⟩⟩ := h.layout
  exact ⟨k,(s.model h).retained,⟨s⟩⟩

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
