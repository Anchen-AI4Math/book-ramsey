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

theorem dual3x0 (hr : Reduced a b twelve[3])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor3Full[0] i j) :
    False := by
  exact Dual.refined hr hf [(7,9,14),(4,9,16),(8,9,19),(5,9,20),(2,9,21),(1,10,11),(2,10,13),(7,10,15),(1,10,17),(1,10,18),(1,10,7),(1,11,12),(4,11,15),(1,11,16),(5,11,18),(5,12,15),(6,12,17),(12,13,15),(2,13,7),(9,13,8),(9,14,19),(7,15,17),(9,15,7),(12,15,8),(2,16,18),(1,16,7),(4,16,8),(6,17,19),(1,18,7),(3,20,8),(2,21,8),(6,7,8),(-10,9,9),(-3,10,10),(1,14,14),(-22,15,15),(-2,16,16),(-4,17,17),(1,18,18),(-3,19,19),(6,20,20),(5,21,21),(-3,7,7),(-8,8,8)] (0) (0) 0 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
