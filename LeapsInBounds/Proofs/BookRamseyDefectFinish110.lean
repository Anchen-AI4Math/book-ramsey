module
public import LeapsInBounds.Proofs.BookRamseyDefectTrioClose
public import LeapsInBounds.Proofs.BookRamseyDefectGrid00
public import LeapsInBounds.Proofs.BookRamseyDefectGrid20
public import LeapsInBounds.Proofs.BookRamseyDefectGrid21
public import LeapsInBounds.Proofs.BookRamseyDefectGrid23
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

theorem exclude_110 (A : Fin 25 → Fin 25 → ℤ) (h : Avoiding 2 9 A)
    (cap : ∀ u, deg A u ≤ 9) (edges : redEdgeCount A = 110) : False := by
  obtain ⟨c,hc,a,b,hr,_⟩ := Five.Dual.cover_110_four h (degrees_eight_or_nine h cap) edges
  simp only [Five.Dual.fourLeft,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl
  · exact Five.Dual.Grid.G00.exclude a b hr
  · exact Five.Dual.Grid.G20.exclude a b hr
  · exact Five.Dual.Grid.G21.exclude a b hr
  · exact Five.Dual.Grid.G23.exclude a b hr

#print axioms exclude_110
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
