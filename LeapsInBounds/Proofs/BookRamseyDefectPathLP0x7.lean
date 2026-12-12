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

theorem dual0x21 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[21] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,15),(2,9,21),(3,10,12),(3,10,16),(3,10,18),(4,10,21),(1,11,16),(2,11,17),(3,11,7),(3,11,8),(5,12,17),(3,12,18),(4,12,7),(4,12,8),(2,15,21),(5,16,21),(5,17,18),(9,17,7),(9,17,8),(4,18,7),(4,18,8),(3,7,8),(1,9,9),(-2,10,10),(-3,12,12),(3,15,15),(-3,17,17),(-1,18,18),(2,19,19),(2,20,20),(2,21,21),(-10,7,7),(-10,8,8)] (0) (3) 1 (by decide +kernel)

theorem dual0x22 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[22] i j) :
    False := by
  exact Dual.refined hr hf [(27,9,12),(12,9,13),(54,9,15),(21,9,17),(57,9,18),(12,9,7),(12,10,12),(27,10,16),(27,10,20),(15,10,21),(63,11,14),(3,11,16),(111,11,17),(36,11,20),(24,11,7),(21,12,13),(51,12,15),(57,12,18),(12,12,21),(3,13,15),(3,13,7),(21,13,8),(147,14,17),(51,14,20),(39,14,7),(90,15,18),(3,15,7),(45,16,19),(18,16,20),(21,16,21),(87,17,20),(3,17,21),(54,17,7),(3,19,7),(-27,9,9),(-48,11,11),(-24,12,12),(20,13,13),(-82,14,14),(-15,15,15),(-96,17,17),(-15,18,18),(26,19,19),(-34,20,20),(75,21,21),(-61,7,7),(-19,8,8)] (0) (-2) 1 (by decide +kernel)

theorem dual0x23 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[23] i j) :
    False := by
  exact Dual.refined hr hf [(1,15,17),(1,16,19),(1,17,18),(1,17,20),(1,17,21),(-1,17,17)] (0) (0) 1 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
