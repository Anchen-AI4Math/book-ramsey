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

theorem dual0x3 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[3] i j) :
    False := by
  exact Dual.refined hr hf [(1,9,11),(1,10,13),(1,11,12),(1,11,14),(1,11,21),(-1,11,11)] (0) (0) 1 (by decide +kernel)

theorem dual0x4 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[4] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,16),(2,9,21),(3,10,15),(1,10,18),(5,10,21),(5,11,12),(5,11,17),(2,11,18),(9,11,7),(9,11,8),(3,12,15),(3,12,17),(4,12,7),(4,12,8),(3,15,17),(4,15,21),(2,16,21),(4,17,7),(4,17,8),(3,18,7),(3,18,8),(3,7,8),(3,9,9),(-3,11,11),(-1,12,12),(2,13,13),(2,14,14),(-2,15,15),(1,16,16),(-3,17,17),(2,21,21),(-10,7,7),(-10,8,8)] (0) (3) 1 (by decide +kernel)

theorem dual0x5 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[5] i j) :
    False := by
  exact Dual.refined hr hf [(90,9,12),(54,9,16),(51,9,17),(3,9,20),(3,9,8),(45,10,13),(18,10,14),(27,10,15),(3,10,18),(21,10,21),(87,11,14),(21,11,16),(111,11,18),(147,11,19),(3,11,21),(54,11,8),(57,12,16),(57,12,17),(3,13,8),(27,14,15),(36,14,18),(51,14,19),(12,15,17),(15,15,21),(27,16,17),(12,16,20),(12,16,8),(21,17,20),(12,17,21),(63,18,19),(24,18,8),(39,19,8),(21,20,7),(3,20,8),(-15,9,9),(-96,11,11),(-15,12,12),(26,13,13),(-34,14,14),(-27,16,16),(-24,17,17),(-48,18,18),(-82,19,19),(20,20,20),(75,21,21),(-19,7,7),(-61,8,8)] (0) (-2) 1 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
