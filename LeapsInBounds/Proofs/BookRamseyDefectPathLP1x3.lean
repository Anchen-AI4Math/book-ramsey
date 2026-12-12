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

theorem dual1x9 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[9] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,12),(3,9,15),(3,10,13),(12,10,16),(9,10,21),(15,11,12),(3,11,15),(12,11,17),(12,11,18),(27,11,7),(24,11,8),(3,12,13),(12,12,16),(21,12,18),(15,12,7),(12,12,8),(3,14,15),(9,14,20),(3,14,7),(3,14,8),(3,15,8),(12,16,18),(12,16,21),(3,17,21),(9,17,7),(3,17,8),(12,18,7),(12,18,8),(3,21,7),(12,7,8),(9,9,9),(-3,10,10),(-18,11,11),(-15,12,12),(9,13,13),(5,15,15),(-13,16,16),(-1,17,17),(-13,18,18),(11,19,19),(2,20,20),(5,21,21),(-27,7,7),(-21,8,8)] (0) (0) 0 (by decide +kernel)

theorem dual1x10 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[10] i j) :
    False := by
  exact Dual.refined hr hf [(6,9,12),(3,9,15),(3,9,18),(1,10,13),(2,10,16),(3,11,14),(6,11,17),(6,11,20),(1,11,8),(3,12,15),(3,12,18),(1,14,16),(2,14,17),(2,14,20),(1,15,18),(1,16,21),(4,17,20),(1,17,8),(2,20,8),(1,21,7),(-3,9,9),(-4,11,11),(-3,12,12),(2,13,13),(-1,14,14),(-1,15,15),(-3,17,17),(-1,18,18),(3,19,19),(-3,20,20),(2,21,21),(-1,8,8)] (0) (0) 0 (by decide +kernel)

theorem dual1x11 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[11] i j) :
    False := by
  exact Dual.refined hr hf [(6,9,11),(3,9,19),(3,9,20),(3,9,8),(3,10,13),(6,10,16),(3,10,17),(3,10,21),(3,11,19),(3,11,20),(3,11,8),(3,13,16),(3,13,17),(3,13,7),(3,14,16),(3,14,7),(3,16,21),(-4,9,9),(-4,10,10),(-4,11,11),(2,12,12),(-1,13,13),(2,14,14),(-6,16,16),(-3,17,17),(-1,21,21)] (0) (-3) 0 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
