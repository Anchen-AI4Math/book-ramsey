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

theorem dual1x21 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[21] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,15),(3,9,17),(3,9,20),(3,9,7),(12,10,12),(12,10,16),(12,10,18),(12,10,21),(12,11,17),(3,11,21),(3,11,7),(9,11,8),(12,12,17),(21,12,18),(12,12,7),(12,12,8),(9,14,20),(3,15,18),(3,16,19),(9,16,21),(15,17,18),(24,17,7),(27,17,8),(3,18,19),(12,18,7),(15,18,8),(3,20,7),(3,20,8),(3,21,8),(12,7,8),(5,9,9),(-13,10,10),(-1,11,11),(-13,12,12),(9,13,13),(11,15,15),(-1,16,16),(-16,17,17),(-13,18,18),(9,19,19),(7,21,21),(-23,7,7),(-29,8,8)] (0) (2) 0 (by decide +kernel)

theorem dual1x22 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[22] i j) :
    False := by
  exact Dual.refined hr hf [(1,9,12),(3,9,15),(3,9,18),(1,10,16),(1,10,20),(4,11,14),(6,11,17),(2,11,20),(1,11,7),(3,12,15),(3,12,18),(6,14,17),(2,14,20),(2,14,7),(6,15,18),(2,16,19),(3,17,20),(1,17,7),(1,19,21),(1,21,8),(-1,9,9),(1,10,10),(-3,11,11),(-1,12,12),(3,13,13),(-3,14,14),(-3,15,15),(-4,17,17),(-3,18,18),(1,19,19),(-1,20,20),(2,21,21),(-1,7,7)] (0) (0) 0 (by decide +kernel)

theorem dual1x23 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[23] i j) :
    False := by
  exact Dual.refined hr hf [(1,15,17),(1,16,19),(1,17,18),(1,17,20),(1,17,21),(-1,17,17)] (0) (0) 0 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
