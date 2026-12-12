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

theorem dual2x0 (hr : Reduced a b twelve[2])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor2Full[0] i j) :
    False := by
  exact Dual.refined hr hf [(1,9,10),(1,9,7),(1,10,13),(1,10,21),(2,10,7),(1,11,12),(1,11,14),(1,12,14),(1,13,7),(1,21,7),(-1,10,10),(-2,7,7)] (0) (0) 0 (by decide +kernel)

theorem dual2x1 (hr : Reduced a b twelve[2])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor2Full[1] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,11),(12,9,16),(6,9,19),(6,10,13),(21,10,15),(12,10,7),(9,10,8),(9,11,12),(3,11,14),(3,11,16),(3,11,17),(3,11,18),(3,11,8),(6,12,15),(3,12,16),(3,12,17),(3,13,15),(6,14,19),(12,15,17),(9,15,18),(3,15,19),(15,15,21),(3,15,7),(3,18,20),(3,7,8),(-3,9,9),(-21,10,10),(4,13,13),(4,14,14),(-27,15,15),(3,18,18),(1,19,19),(10,20,20),(6,21,21),(-8,7,7),(-5,8,8)] (0) (0) 0 (by decide +kernel)

theorem dual2x2 (hr : Reduced a b twelve[2])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor2Full[2] i j) :
    False := by
  exact Dual.refined hr hf [(12,9,11),(9,9,12),(3,9,13),(21,9,16),(6,9,18),(3,9,19),(15,9,21),(3,9,7),(12,10,15),(3,10,17),(3,10,18),(3,11,17),(3,11,18),(3,12,14),(3,12,17),(6,13,15),(6,13,20),(3,15,17),(6,16,19),(12,16,7),(9,16,8),(9,17,18),(3,17,20),(3,17,8),(3,7,8),(-27,9,9),(3,12,12),(1,13,13),(10,14,14),(-3,15,15),(-21,16,16),(4,19,19),(4,20,20),(6,21,21),(-8,7,7),(-5,8,8)] (0) (0) 0 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
