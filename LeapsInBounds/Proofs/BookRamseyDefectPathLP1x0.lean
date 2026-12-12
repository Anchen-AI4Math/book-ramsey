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

theorem dual1x0 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[0] i j) :
    False := by
  exact Dual.refined hr hf [(10,9,10),(13,9,11),(2,10,13),(5,10,17),(5,10,18),(13,10,20),(1,10,7),(1,10,8),(3,11,14),(5,11,16),(8,11,18),(7,11,19),(8,12,14),(7,12,16),(8,12,17),(7,13,17),(13,14,16),(1,14,7),(1,14,8),(8,15,16),(12,15,17),(6,16,19),(1,16,7),(1,16,8),(2,17,20),(6,18,20),(1,20,7),(1,20,8),(-2,9,9),(-9,10,10),(-7,11,11),(6,13,13),(-2,14,14),(-2,15,15),(-15,16,16),(-7,17,17),(-2,20,20),(13,21,21),(-2,7,7),(-2,8,8)] (0) (-1) 0 (by decide +kernel)

theorem dual1x1 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[1] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,10),(3,9,11),(3,9,12),(15,9,16),(3,9,8),(3,10,13),(6,10,16),(3,11,12),(12,11,16),(6,11,19),(9,12,16),(6,12,17),(3,12,19),(3,12,7),(6,12,8),(6,13,20),(6,13,21),(6,14,16),(3,15,17),(9,16,8),(3,17,18),(3,17,21),(3,17,8),(3,18,21),(3,18,7),(3,19,8),(6,20,8),(6,21,7),(3,7,8),(-3,9,9),(-6,12,12),(-2,13,13),(4,14,14),(3,15,15),(-15,16,16),(-3,17,17),(1,19,19),(-2,20,20),(-5,7,7),(-11,8,8)] (0) (-1) 0 (by decide +kernel)

theorem dual1x2 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[2] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,10),(51,9,12),(21,9,16),(21,9,17),(6,9,7),(24,10,13),(3,10,19),(30,11,14),(27,11,18),(15,11,19),(3,11,8),(24,12,16),(27,12,17),(3,12,19),(6,12,7),(3,13,17),(18,13,20),(9,13,21),(6,14,15),(27,14,18),(12,14,19),(9,16,17),(6,16,21),(9,17,21),(3,18,19),(18,18,21),(3,18,8),(3,19,8),(3,20,8),(-21,9,9),(3,10,10),(-3,11,11),(-24,12,12),(-9,13,13),(7,15,15),(-17,16,16),(-20,17,17),(-17,18,18),(1,19,19),(-2,20,20),(10,21,21)] (0) (-6) 0 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
