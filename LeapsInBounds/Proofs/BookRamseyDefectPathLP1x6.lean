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

theorem dual1x18 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[18] i j) :
    False := by
  exact Dual.refined hr hf [(2,9,16),(1,9,20),(1,9,21),(1,10,11),(3,10,15),(3,10,18),(3,11,15),(3,11,18),(4,12,13),(6,12,17),(2,12,20),(1,12,8),(6,13,17),(2,13,20),(2,13,8),(6,15,18),(1,16,19),(3,17,20),(1,17,8),(1,21,7),(-1,10,10),(-1,11,11),(-3,12,12),(-3,13,13),(3,14,14),(-3,15,15),(-4,17,17),(-3,18,18),(2,19,19),(-1,20,20),(2,21,21),(-1,8,8)] (0) (0) 0 (by decide +kernel)

theorem dual1x19 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[19] i j) :
    False := by
  exact Dual.refined hr hf [(6,9,16),(3,9,19),(3,9,20),(3,9,21),(3,12,16),(3,12,19),(3,13,15),(3,13,17),(3,14,15),(3,14,17),(6,15,17),(3,15,8),(3,16,19),(3,16,21),(3,17,8),(3,19,7),(3,20,7),(-6,9,9),(-3,12,12),(-4,15,15),(-4,16,16),(-4,17,17),(2,18,18),(-1,19,19),(2,20,20),(-1,21,21)] (0) (-3) 0 (by decide +kernel)

theorem dual1x20 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[20] i j) :
    False := by
  exact Dual.refined hr hf [(9,9,12),(21,9,15),(24,9,18),(6,9,21),(6,10,20),(3,11,14),(27,11,17),(27,11,20),(18,11,21),(3,11,7),(21,12,15),(27,12,18),(3,12,19),(9,12,21),(18,13,19),(3,13,7),(3,14,16),(15,14,17),(3,14,18),(12,14,20),(3,14,7),(3,15,16),(51,15,18),(6,15,8),(24,16,19),(30,17,20),(3,17,7),(6,18,8),(9,19,21),(-17,9,9),(7,10,10),(-17,11,11),(-20,12,12),(-2,13,13),(1,14,14),(-21,15,15),(3,16,16),(-3,17,17),(-24,18,18),(-9,19,19),(10,21,21)] (0) (-6) 0 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
