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

theorem dual0x6 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[6] i j) :
    False := by
  exact Dual.refined hr hf [(6,9,10),(5,9,12),(96,9,15),(2,9,19),(22,9,8),(52,10,13),(18,10,14),(2,10,19),(29,10,21),(90,11,15),(30,11,20),(20,11,8),(75,12,15),(32,12,18),(10,12,20),(4,12,21),(25,12,7),(58,12,8),(4,13,17),(16,13,19),(42,13,21),(54,14,15),(4,14,16),(1,15,20),(19,15,21),(28,15,7),(72,15,8),(19,16,18),(15,17,18),(4,17,19),(40,17,21),(32,17,7),(19,18,21),(17,18,8),(13,19,8),(2,20,7),(8,20,8),(21,21,7),(37,7,8),(15,9,9),(-10,10,10),(17,11,11),(-25,12,12),(-26,13,13),(12,14,14),(-100,15,15),(26,16,16),(-10,17,17),(-6,18,18),(5,20,20),(-63,7,7),(-92,8,8)] (0) (5) 1 (by decide +kernel)

theorem dual0x7 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[7] i j) :
    False := by
  exact Dual.refined hr hf [(30,9,12),(15,9,15),(12,9,18),(6,9,7),(12,10,13),(3,10,20),(18,11,14),(15,11,17),(9,11,20),(3,11,21),(3,11,8),(15,12,15),(15,12,18),(3,12,7),(9,13,19),(6,13,21),(3,14,16),(15,14,17),(6,14,20),(6,15,18),(3,15,21),(3,15,7),(3,15,8),(3,17,20),(12,17,21),(3,17,8),(3,18,21),(3,18,8),(3,19,8),(3,20,8),(-13,9,9),(2,10,10),(-4,11,11),(-13,12,12),(-1,13,13),(2,14,14),(-15,15,15),(3,16,16),(-12,17,17),(-12,18,18),(5,21,21),(-3,8,8)] (0) (-3) 1 (by decide +kernel)

theorem dual0x8 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[8] i j) :
    False := by
  exact Dual.refined hr hf [(1,9,11),(1,10,13),(1,11,12),(1,11,14),(1,11,21),(-1,11,11)] (0) (0) 1 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
