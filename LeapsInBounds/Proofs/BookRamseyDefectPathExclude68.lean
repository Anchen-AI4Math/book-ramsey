module
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC6Join
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC8Join
public import LeapsInBounds.Proofs.BookRamseyDefectPathComplete6
public import LeapsInBounds.Proofs.BookRamseyDefectPathComplete8
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP68

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

open Project

theorem exclude6 (hr : Reduced a b twelve[6]) : False := by
  obtain ⟨b',x,y,h',hx,hy,ex,ey⟩ := normal_sides (by decide +kernel) hr
  obtain ⟨z,hz,hf⟩ := tables6 h' hx hy ex ey
  exact complete6 (fun h m r => byLP6 h m r) h' hz hf

#print axioms exclude6

theorem exclude8 (hr : Reduced a b twelve[8]) : False := by
  obtain ⟨b',x,y,h',hx,hy,ex,ey⟩ := normal_sides (by decide +kernel) hr
  obtain ⟨z,hz,hf⟩ := tables8 h' hx hy ex ey
  exact complete8 (fun h m r => byLP8 h m r) h' hz hf

#print axioms exclude8

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
