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

theorem dual0x18 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[18] i j) :
    False := by
  exact Dual.refined hr hf [(12,9,11),(27,9,16),(27,9,20),(15,9,21),(27,10,11),(12,10,14),(54,10,15),(21,10,17),(57,10,18),(12,10,8),(21,11,14),(51,11,15),(57,11,18),(12,11,21),(63,12,13),(3,12,16),(111,12,17),(36,12,20),(24,12,8),(147,13,17),(51,13,20),(39,13,8),(3,14,15),(21,14,7),(3,14,8),(90,15,18),(3,15,8),(45,16,19),(18,16,20),(21,16,21),(87,17,20),(3,17,21),(54,17,8),(3,19,8),(-27,10,10),(-24,11,11),(-48,12,12),(-82,13,13),(20,14,14),(-15,15,15),(-96,17,17),(-15,18,18),(26,19,19),(-34,20,20),(75,21,21),(-19,7,7),(-61,8,8)] (0) (-2) 1 (by decide +kernel)

theorem dual0x19 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[19] i j) :
    False := by
  exact Dual.refined hr hf [(2,9,16),(1,9,19),(1,9,20),(1,9,21),(1,15,17),(1,15,18),(1,16,19),(1,16,20),(1,16,21),(1,17,18),(-2,9,9),(-1,16,16)] (0) (0) 1 (by decide +kernel)

theorem dual0x20 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[20] i j) :
    False := by
  exact Dual.refined hr hf [(6,9,12),(15,9,15),(15,9,18),(3,9,21),(3,9,7),(3,9,8),(3,10,20),(3,11,14),(15,11,17),(15,11,20),(12,11,21),(3,11,7),(12,12,15),(15,12,18),(3,12,21),(3,12,7),(9,13,19),(3,13,7),(3,14,16),(9,14,17),(6,14,20),(3,14,7),(30,15,18),(6,15,8),(12,16,19),(18,17,20),(3,17,21),(3,17,7),(3,18,8),(6,19,21),(-15,9,9),(3,10,10),(-12,11,11),(-12,12,12),(-13,15,15),(2,16,16),(-4,17,17),(-13,18,18),(-1,19,19),(2,20,20),(5,21,21),(-3,7,7)] (0) (-3) 1 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
