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

theorem dual1x3 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[3] i j) :
    False := by
  exact Dual.refined hr hf [(1,9,11),(1,10,13),(1,11,12),(1,11,14),(1,11,21),(-1,11,11)] (0) (0) 0 (by decide +kernel)

theorem dual1x4 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[4] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,12),(3,9,16),(3,10,13),(12,10,15),(9,10,21),(15,11,12),(3,11,16),(12,11,17),(12,11,18),(27,11,7),(24,11,8),(3,12,13),(12,12,15),(21,12,17),(15,12,7),(12,12,8),(3,14,16),(9,14,19),(3,14,7),(3,14,8),(12,15,17),(12,15,21),(3,16,8),(12,17,7),(12,17,8),(3,18,21),(9,18,7),(3,18,8),(3,21,7),(12,7,8),(11,9,9),(-1,10,10),(-16,11,11),(-13,12,12),(11,13,13),(2,14,14),(-15,15,15),(3,16,16),(-15,17,17),(-3,18,18),(9,20,20),(5,21,21),(-27,7,7),(-21,8,8)] (0) (0) 0 (by decide +kernel)

theorem dual1x5 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[5] i j) :
    False := by
  exact Dual.refined hr hf [(6,9,12),(3,9,16),(3,9,17),(2,10,13),(1,10,15),(3,11,14),(6,11,18),(6,11,19),(1,11,8),(3,12,16),(3,12,17),(1,13,21),(1,14,15),(2,14,18),(2,14,19),(1,16,17),(4,18,19),(1,18,8),(2,19,8),(1,21,7),(-2,9,9),(1,10,10),(-3,11,11),(-2,12,12),(2,13,13),(-2,16,16),(-2,17,17),(-4,18,18),(-4,19,19),(2,20,20),(2,21,21),(-1,8,8)] (0) (0) 0 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
