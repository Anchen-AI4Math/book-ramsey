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

theorem dual0x9 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[9] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,15),(2,9,21),(3,10,16),(1,10,17),(5,10,21),(5,11,12),(2,11,17),(5,11,18),(9,11,7),(9,11,8),(3,12,16),(3,12,18),(4,12,7),(4,12,8),(2,15,21),(3,16,18),(4,16,21),(3,17,7),(3,17,8),(4,18,7),(4,18,8),(3,7,8),(3,9,9),(-3,11,11),(-1,12,12),(2,13,13),(2,14,14),(1,15,15),(-2,16,16),(-3,18,18),(2,21,21),(-10,7,7),(-10,8,8)] (0) (3) 1 (by decide +kernel)

theorem dual0x10 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[10] i j) :
    False := by
  exact Dual.refined hr hf [(90,9,12),(54,9,15),(51,9,18),(3,9,19),(3,9,8),(45,10,13),(18,10,14),(27,10,16),(3,10,17),(21,10,21),(87,11,14),(21,11,15),(111,11,17),(147,11,20),(3,11,21),(54,11,8),(57,12,15),(57,12,18),(3,13,8),(27,14,16),(36,14,17),(51,14,20),(27,15,18),(12,15,19),(12,15,8),(12,16,18),(15,16,21),(63,17,20),(24,17,8),(21,18,19),(12,18,21),(21,19,7),(3,19,8),(39,20,8),(-15,9,9),(-96,11,11),(-15,12,12),(26,13,13),(-34,14,14),(-27,15,15),(-48,17,17),(-24,18,18),(20,19,19),(-82,20,20),(75,21,21),(-19,7,7),(-61,8,8)] (0) (-2) 1 (by decide +kernel)

theorem dual0x11 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[11] i j) :
    False := by
  exact Dual.refined hr hf [(1,9,11),(1,9,12),(1,10,13),(1,10,14),(2,10,16),(1,10,21),(1,11,12),(1,13,16),(1,14,16),(1,16,21),(-1,10,10),(-2,16,16)] (0) (0) 1 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
