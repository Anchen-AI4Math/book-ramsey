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

theorem dual0x0 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[0] i j) :
    False := by
  exact Dual.refined hr hf [(9,9,10),(15,9,11),(15,10,13),(3,10,17),(15,10,18),(21,10,20),(21,10,21),(6,10,8),(3,11,14),(3,11,16),(9,11,18),(6,11,19),(18,12,14),(15,12,16),(9,12,17),(6,12,8),(6,13,17),(3,13,7),(21,14,16),(6,14,7),(3,14,8),(9,15,16),(15,15,17),(15,16,19),(21,16,21),(6,16,8),(3,17,20),(18,18,20),(6,18,8),(3,19,7),(6,20,7),(3,20,8),(-30,10,10),(-3,11,11),(-9,12,12),(3,13,13),(-3,14,14),(2,15,15),(-28,16,16),(-1,17,17),(-7,18,18),(5,19,19),(-1,20,20),(2,21,21),(-6,8,8)] (0) (-6) 1 (by decide +kernel)

theorem dual0x1 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[1] i j) :
    False := by
  exact Dual.refined hr hf [(6,9,10),(5,9,12),(96,9,16),(2,9,20),(22,9,8),(52,10,13),(18,10,14),(2,10,20),(29,10,21),(90,11,16),(30,11,19),(20,11,8),(75,12,16),(32,12,17),(10,12,19),(4,12,21),(25,12,7),(58,12,8),(4,13,18),(16,13,20),(42,13,21),(4,14,15),(54,14,16),(19,15,17),(1,16,19),(19,16,21),(28,16,7),(72,16,8),(15,17,18),(19,17,21),(17,17,8),(4,18,20),(40,18,21),(32,18,7),(2,19,7),(8,19,8),(13,20,8),(21,21,7),(37,7,8),(15,9,9),(-10,10,10),(17,11,11),(-25,12,12),(-26,13,13),(12,14,14),(26,15,15),(-100,16,16),(-6,17,17),(-10,18,18),(5,19,19),(-63,7,7),(-92,8,8)] (0) (5) 1 (by decide +kernel)

theorem dual0x2 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[2] i j) :
    False := by
  exact Dual.refined hr hf [(30,9,12),(15,9,16),(12,9,17),(6,9,7),(12,10,13),(3,10,19),(18,11,14),(15,11,18),(9,11,19),(3,11,21),(3,11,8),(15,12,16),(15,12,17),(3,12,7),(9,13,20),(6,13,21),(3,14,15),(15,14,18),(6,14,19),(6,16,17),(3,16,21),(3,16,7),(3,16,8),(3,17,21),(3,17,8),(3,18,19),(12,18,21),(3,18,8),(3,19,8),(3,20,8),(-13,9,9),(2,10,10),(-4,11,11),(-13,12,12),(-1,13,13),(2,14,14),(3,15,15),(-15,16,16),(-12,17,17),(-12,18,18),(5,21,21),(-3,8,8)] (0) (-3) 1 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
