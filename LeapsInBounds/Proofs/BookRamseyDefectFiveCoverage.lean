module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveCheck3
public import LeapsInBounds.Proofs.BookRamseyDefectFiveReach0
public import LeapsInBounds.Proofs.BookRamseyDefectFiveReach1
public import LeapsInBounds.Proofs.BookRamseyDefectFiveReach2
public import LeapsInBounds.Proofs.BookRamseyDefectFiveReach3

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem cover_110 {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (d : ∀ u, deg A u = 8 ∨ deg A u = 9) (edges : redEdgeCount A = 110) :
    ∃ c ∈ designs, Occurs A c := by
  obtain ⟨K,hK,a,hk⟩ := low_cover h d edges
  have hx := constraints h d a K hk
  have hn (t) : 0 ≤ spectrum a t := by unfold spectrum; omega
  change K ∈ [low[0],low[1],low[2],low[3]] at hK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl|rfl|rfl|rfl
  · exact realize_raw h d a _ hk raw0 raw0_checked (reach0 _ hn hx)
  · exact realize_raw h d a _ hk raw1 raw1_checked (reach1 _ hn hx)
  · exact realize_raw h d a _ hk raw2 raw2_checked (reach2 _ hn hx)
  · exact realize_raw h d a _ hk raw3 raw3_checked (reach3 _ hn hx)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five


