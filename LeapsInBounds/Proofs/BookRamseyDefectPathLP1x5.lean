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

theorem dual1x15 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[15] i j) :
    False := by
  exact Dual.refined hr hf [(12,9,11),(12,9,16),(12,9,18),(12,9,21),(3,10,15),(3,10,17),(3,10,20),(3,10,8),(12,11,17),(21,11,18),(12,11,7),(12,11,8),(12,12,17),(3,12,21),(9,12,7),(3,12,8),(9,13,20),(3,15,18),(3,16,19),(9,16,21),(15,17,18),(27,17,7),(24,17,8),(3,18,19),(15,18,7),(12,18,8),(3,20,7),(3,20,8),(3,21,7),(12,7,8),(-13,9,9),(5,10,10),(-13,11,11),(-1,12,12),(9,14,14),(11,15,15),(-1,16,16),(-16,17,17),(-13,18,18),(9,19,19),(7,21,21),(-29,7,7),(-23,8,8)] (0) (2) 0 (by decide +kernel)

theorem dual1x16 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[16] i j) :
    False := by
  exact Dual.refined hr hf [(1,15,17),(1,16,19),(1,17,18),(1,17,20),(1,17,21),(-1,17,17)] (0) (0) 0 (by decide +kernel)

theorem dual1x17 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[17] i j) :
    False := by
  exact Dual.refined hr hf [(6,9,20),(9,10,11),(21,10,15),(24,10,18),(6,10,21),(21,11,15),(27,11,18),(3,11,19),(9,11,21),(3,12,13),(27,12,17),(27,12,20),(18,12,21),(3,12,8),(3,13,16),(15,13,17),(3,13,18),(12,13,20),(3,13,8),(18,14,19),(3,14,8),(3,15,16),(51,15,18),(6,15,7),(24,16,19),(30,17,20),(3,17,8),(6,18,7),(9,19,21),(7,9,9),(-17,10,10),(-20,11,11),(-17,12,12),(1,13,13),(-2,14,14),(-21,15,15),(3,16,16),(-3,17,17),(-24,18,18),(-9,19,19),(10,21,21)] (0) (-6) 0 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
