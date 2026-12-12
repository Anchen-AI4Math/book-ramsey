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

theorem dual1x12 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[12] i j) :
    False := by
  exact Dual.refined hr hf [(6,9,11),(3,9,19),(3,9,20),(3,9,8),(3,10,13),(6,10,15),(3,10,18),(3,10,21),(3,11,19),(3,11,20),(3,11,8),(3,13,15),(3,13,18),(3,13,7),(3,14,15),(3,14,7),(3,15,21),(-4,9,9),(-4,10,10),(-4,11,11),(2,12,12),(-1,13,13),(2,14,14),(-6,15,15),(-3,18,18),(-1,21,21)] (0) (-3) 0 (by decide +kernel)

theorem dual1x13 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[13] i j) :
    False := by
  exact Dual.refined hr hf [(15,9,15),(6,9,16),(12,9,17),(9,9,18),(6,9,20),(9,9,8),(3,10,12),(3,11,12),(3,11,21),(3,11,7),(6,12,18),(3,12,21),(3,12,8),(6,13,19),(6,13,8),(6,14,17),(3,14,18),(3,14,8),(3,15,16),(3,15,17),(3,15,18),(3,15,8),(3,16,19),(3,17,18),(3,18,7),(6,18,8),(6,19,21),(6,21,7),(3,7,8),(-15,9,9),(3,10,10),(-3,12,12),(-2,13,13),(1,14,14),(-3,15,15),(-6,18,18),(-2,19,19),(4,20,20),(-5,7,7),(-11,8,8)] (0) (-1) 0 (by decide +kernel)

theorem dual1x14 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[14] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,11),(15,10,15),(6,10,16),(12,10,17),(9,10,18),(6,10,20),(9,10,8),(3,11,12),(6,11,18),(3,11,21),(3,11,8),(3,12,21),(3,12,7),(6,13,17),(3,13,18),(3,13,8),(6,14,19),(6,14,8),(3,15,16),(3,15,17),(3,15,18),(3,15,8),(3,16,19),(3,17,18),(3,18,7),(6,18,8),(6,19,21),(6,21,7),(3,7,8),(3,9,9),(-15,10,10),(-3,11,11),(1,13,13),(-2,14,14),(-3,15,15),(-6,18,18),(-2,19,19),(4,20,20),(-5,7,7),(-11,8,8)] (0) (-1) 0 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
