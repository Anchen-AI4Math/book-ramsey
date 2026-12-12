module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveCoverage
public import LeapsInBounds.Proofs.BookRamseyDefectFiveParity
public import LeapsInBounds.Proofs.BookRamseyDefectCuts
public import LeapsInBounds.Proofs.BookRamseyDefectColumn
public import LeapsInBounds.Proofs.BookRamseyDefectSymmetric

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

def remaining : List Design :=
  [designs[0], designs[11], designs[12], designs[15], designs[16], designs[18], designs[21], designs[26], designs[27], designs[29], designs[31], designs[33], designs[36]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem cover_110_remaining {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (d : ∀ u, deg A u = 8 ∨ deg A u = 9) (edges : redEdgeCount A = 110) :
    ∃ c ∈ remaining, Occurs A c := by
  obtain ⟨c,hc,a,b,hr,hs⟩ := cover_110 h d edges
  change c ∈ [designs[0], designs[1], designs[2], designs[3], designs[4], designs[5], designs[6], designs[7], designs[8], designs[9], designs[10], designs[11], designs[12], designs[13], designs[14], designs[15], designs[16], designs[17], designs[18], designs[19], designs[20], designs[21], designs[22], designs[23], designs[24], designs[25], designs[26], designs[27], designs[28], designs[29], designs[30], designs[31], designs[32], designs[33], designs[34], designs[35], designs[36]] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,List.getElem_mem (l := remaining) (n := 0) (by decide),a,b,hr,hs⟩
  · exact False.elim (exclude_columnCases columnCases[1] (List.getElem_mem (by decide)) 0 a b hr)
  · exact False.elim (exclude_cutCases cutCases[0] (List.getElem_mem (by decide)) 0 a b hr)
  · exact False.elim (exclude_cutCases cutCases[1] (List.getElem_mem (by decide)) 0 a b hr)
  · exact False.elim (exclude_cutCases cutCases[2] (List.getElem_mem (by decide)) 0 a b hr)
  · exact False.elim (exclude_cutCases cutCases[3] (List.getElem_mem (by decide)) 0 a b hr)
  · exact False.elim (exclude_cutCases cutCases[4] (List.getElem_mem (by decide)) 0 a b hr)
  · exact False.elim (exclude_cutCases cutCases[5] (List.getElem_mem (by decide)) 0 a b hr)
  · exact False.elim (exclude_emptyDouble a b hr)
  · exact False.elim (exclude_columnCases columnCases[2] (List.getElem_mem (by decide)) 1 a b hr)
  · exact False.elim (exclude_columnCases columnCases[3] (List.getElem_mem (by decide)) 1 a b hr)
  · exact ⟨_,List.getElem_mem (l := remaining) (n := 1) (by decide),a,b,hr,hs⟩
  · exact ⟨_,List.getElem_mem (l := remaining) (n := 2) (by decide),a,b,hr,hs⟩
  · exact False.elim (exclude_symmCases symmCases[0] (List.getElem_mem (by decide)) 1 a b hr)
  · exact False.elim (exclude_symmCases symmCases[1] (List.getElem_mem (by decide)) 1 a b hr)
  · exact ⟨_,List.getElem_mem (l := remaining) (n := 3) (by decide),a,b,hr,hs⟩
  · exact ⟨_,List.getElem_mem (l := remaining) (n := 4) (by decide),a,b,hr,hs⟩
  · exact False.elim (exclude_symmCases symmCases[2] (List.getElem_mem (by decide)) 1 a b hr)
  · exact ⟨_,List.getElem_mem (l := remaining) (n := 5) (by decide),a,b,hr,hs⟩
  · exact False.elim (exclude_symmCases symmCases[3] (List.getElem_mem (by decide)) 1 a b hr)
  · exact False.elim (exclude_columnCases columnCases[4] (List.getElem_mem (by decide)) 1 a b hr)
  · exact ⟨_,List.getElem_mem (l := remaining) (n := 6) (by decide),a,b,hr,hs⟩
  · exact False.elim (exclude_cutCases cutCases[6] (List.getElem_mem (by decide)) 1 a b hr)
  · exact False.elim (exclude_cutCases cutCases[7] (List.getElem_mem (by decide)) 1 a b hr)
  · exact False.elim (exclude_cutCases cutCases[8] (List.getElem_mem (by decide)) 1 a b hr)
  · exact False.elim (exclude_cutCases cutCases[9] (List.getElem_mem (by decide)) 1 a b hr)
  · exact ⟨_,List.getElem_mem (l := remaining) (n := 7) (by decide),a,b,hr,hs⟩
  · exact ⟨_,List.getElem_mem (l := remaining) (n := 8) (by decide),a,b,hr,hs⟩
  · exact False.elim (exclude_columnCases columnCases[5] (List.getElem_mem (by decide)) 2 a b hr)
  · exact ⟨_,List.getElem_mem (l := remaining) (n := 9) (by decide),a,b,hr,hs⟩
  · exact False.elim (exclude_cutCases cutCases[10] (List.getElem_mem (by decide)) 2 a b hr)
  · exact ⟨_,List.getElem_mem (l := remaining) (n := 10) (by decide),a,b,hr,hs⟩
  · exact False.elim (exclude_cutCases cutCases[11] (List.getElem_mem (by decide)) 2 a b hr)
  · exact ⟨_,List.getElem_mem (l := remaining) (n := 11) (by decide),a,b,hr,hs⟩
  · exact False.elim (exclude_cutCases cutCases[12] (List.getElem_mem (by decide)) 2 a b hr)
  · exact False.elim (exclude_cutCases cutCases[13] (List.getElem_mem (by decide)) 2 a b hr)
  · exact ⟨_,List.getElem_mem (l := remaining) (n := 12) (by decide),a,b,hr,hs⟩

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

