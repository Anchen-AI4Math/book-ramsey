module
public import LeapsInBounds.Proofs.BookRamseyDefectTrPrune
public import LeapsInBounds.Proofs.BookRamseyDefectTrK2
public import LeapsInBounds.Proofs.BookRamseyDefectTrK3
public import LeapsInBounds.Proofs.BookRamseyDefectTrK5
public import LeapsInBounds.Proofs.BookRamseyDefectTrK6
public import LeapsInBounds.Proofs.BookRamseyDefectTrK7
public import LeapsInBounds.Proofs.BookRamseyDefectTrK9
public import LeapsInBounds.Proofs.BookRamseyDefectTrK11
public import LeapsInBounds.Proofs.BookRamseyDefectTrK12
public import LeapsInBounds.Proofs.BookRamseyDefectTrK14
public import LeapsInBounds.Proofs.BookRamseyDefectTrK16
public import LeapsInBounds.Proofs.BookRamseyDefectTrK17
public import LeapsInBounds.Proofs.BookRamseyDefectTrK20
public import LeapsInBounds.Proofs.BookRamseyDefectTrK22
public import LeapsInBounds.Proofs.BookRamseyDefectTrK25
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
open Orbit

theorem Frame.canonical {r d : Mat} (h : Frame r d) :
    ∃ k ∈ remaining, ∃ s : Layout r k, Canon k s.block := by
  obtain ⟨k,hk,⟨s⟩⟩ := h.refined
  obtain ⟨l,hl⟩ := Orbit.minimum s
  refine ⟨k,hk,l,?_⟩
  have hm := l.limited h
  simp only [remaining,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact K2.cover hm hl
  · exact K3.cover hm hl
  · exact K5.cover hm hl
  · exact K6.cover hm hl
  · exact K7.cover hm hl
  · exact K9.cover hm hl
  · exact K11.cover hm hl
  · exact K12.cover hm hl
  · exact K14.cover hm hl
  · exact K16.cover hm hl
  · exact K17.cover hm hl
  · exact K20.cover hm hl
  · exact K22.cover hm hl
  · exact K25.cover hm hl

theorem Frame.canonical_block {r d : Mat} (h : Frame r d) :
    ∃ k ∈ remaining, ∃ s : Layout r k, ∃ a ∈ table k, s.block = Model.red a := by
  obtain ⟨k,hk,s,hs⟩ := h.canonical
  exact ⟨k,hk,s,hs.enforce (s.model h)⟩

theorem Orbit.card_table : (remaining.map fun k => (table k).length).sum = 766 := by
  decide +kernel

#print axioms Frame.canonical_block
#print axioms Orbit.card_table
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
