module
public import LeapsInBounds.Proofs.BookRamseyDefectPathLPMarked
public import LeapsInBounds.Proofs.BookRamseyDefectPathFull04
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator
local instance : NeZero p.n := ⟨by decide⟩

set_option maxHeartbeats 250000000
set_option maxRecDepth 8192
variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}
  {t : Choice}

theorem dual4x0 (hr : Reduced a b twelve[4])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor4Full[0] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,16),(3,11,18),(3,12,17),(3,15,7),(3,15,8),(3,21,8),(1,13,13),(1,14,14),(-3,15,15),(1,19,19),(1,20,20),(-2,7,7),(-2,8,8)] (0) (0) 0 (by decide +kernel)

theorem dual4x1 (hr : Reduced a b twelve[4])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor4Full[1] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,7),(3,9,8),(3,10,15),(3,11,18),(3,12,17),(3,21,8),(-3,9,9),(1,13,13),(1,14,14),(1,19,19),(1,20,20),(-2,7,7),(-2,8,8)] (0) (0) 0 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
