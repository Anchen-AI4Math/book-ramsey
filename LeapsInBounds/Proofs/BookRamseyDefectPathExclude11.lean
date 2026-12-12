module
public import LeapsInBounds.Proofs.BookRamseyDefectPathSideNormal
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC110
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC111
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC112
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC113
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC114

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


open Project
variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

/-- No realization has the pivot pattern 107015 with the marks at
vertices 14 and 19. There is one canonical X side and five Y sides. -/
theorem exclude11 (hr : Reduced a b twelve[11]) : False := by
  obtain ⟨b',x,y,h',hx,hy,ex,ey⟩ := normal_sides (by decide +kernel) hr
  obtain ⟨f,hf⟩ := exists_fit h' ex ey
  change x ∈ [sideE[0]] at hx
  change y ∈ [sideD[0],sideD[1],sideD[2],sideD[3],sideD[4]] at hy
  rw [List.mem_singleton] at hx
  subst x
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl
  · exact check_sound ok11_0 f hf
  · exact check_sound ok11_1 f hf
  · exact check_sound ok11_2 f hf
  · exact check_sound ok11_3 f hf
  · exact check_sound ok11_4 f hf

#print axioms exclude11
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
