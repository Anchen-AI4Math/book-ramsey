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

theorem dual1x6 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[6] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,10),(3,9,11),(3,9,12),(15,9,15),(3,9,8),(3,10,13),(6,10,15),(3,11,12),(12,11,15),(6,11,20),(9,12,15),(6,12,18),(3,12,20),(3,12,7),(6,12,8),(6,13,19),(6,13,21),(6,14,15),(9,15,8),(3,16,18),(3,17,18),(3,17,21),(3,17,7),(3,18,21),(3,18,8),(6,19,8),(3,20,8),(6,21,7),(3,7,8),(-3,9,9),(-6,12,12),(-2,13,13),(4,14,14),(-15,15,15),(3,16,16),(-3,18,18),(-2,19,19),(1,20,20),(-5,7,7),(-11,8,8)] (0) (-1) 0 (by decide +kernel)

theorem dual1x7 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[7] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,10),(51,9,12),(21,9,15),(21,9,18),(6,9,7),(24,10,13),(3,10,20),(30,11,14),(27,11,17),(15,11,20),(3,11,8),(24,12,15),(27,12,18),(3,12,20),(6,12,7),(3,13,18),(18,13,19),(9,13,21),(6,14,16),(27,14,17),(12,14,20),(9,15,18),(6,15,21),(3,17,20),(18,17,21),(3,17,8),(9,18,21),(3,19,8),(3,20,8),(-20,9,9),(4,10,10),(-2,11,11),(-23,12,12),(-8,13,13),(1,14,14),(-18,15,15),(6,16,16),(-18,17,17),(-21,18,18),(-3,19,19),(10,21,21)] (0) (-6) 0 (by decide +kernel)

theorem dual1x8 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[8] i j) :
    False := by
  exact Dual.refined hr hf [(1,9,11),(1,10,13),(1,11,12),(1,11,14),(1,11,21),(-1,11,11)] (0) (0) 0 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
