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

theorem dual0x12 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[12] i j) :
    False := by
  exact Dual.refined hr hf [(1,9,11),(1,9,12),(1,10,13),(1,10,14),(2,10,15),(1,10,21),(1,11,12),(1,13,15),(1,14,15),(1,15,21),(-1,10,10),(-2,15,15)] (0) (0) 1 (by decide +kernel)

theorem dual0x13 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[13] i j) :
    False := by
  exact Dual.refined hr hf [(1,9,14),(96,9,15),(90,9,17),(75,9,18),(54,9,20),(19,9,21),(28,9,7),(72,9,8),(19,10,12),(4,10,20),(15,11,12),(4,11,13),(4,11,19),(40,11,21),(32,11,7),(32,12,18),(19,12,21),(17,12,8),(2,13,15),(2,13,16),(16,13,19),(13,13,8),(30,14,17),(10,14,18),(2,14,7),(8,14,8),(6,15,16),(5,15,18),(22,15,8),(52,16,19),(18,16,20),(29,16,21),(20,17,8),(4,18,21),(25,18,7),(58,18,8),(42,19,21),(21,21,7),(37,7,8),(-100,9,9),(26,10,10),(-10,11,11),(-6,12,12),(5,14,14),(15,15,15),(-10,16,16),(17,17,17),(-25,18,18),(-26,19,19),(12,20,20),(-63,7,7),(-92,8,8)] (0) (5) 1 (by decide +kernel)

theorem dual0x14 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[14] i j) :
    False := by
  exact Dual.refined hr hf [(19,9,11),(4,9,20),(1,10,13),(96,10,15),(90,10,17),(75,10,18),(54,10,20),(19,10,21),(28,10,7),(72,10,8),(15,11,12),(32,11,18),(19,11,21),(17,11,8),(4,12,14),(4,12,19),(40,12,21),(32,12,7),(30,13,17),(10,13,18),(2,13,7),(8,13,8),(2,14,15),(2,14,16),(16,14,19),(13,14,8),(6,15,16),(5,15,18),(22,15,8),(52,16,19),(18,16,20),(29,16,21),(20,17,8),(4,18,21),(25,18,7),(58,18,8),(42,19,21),(21,21,7),(37,7,8),(26,9,9),(-100,10,10),(-6,11,11),(-10,12,12),(5,13,13),(15,15,15),(-10,16,16),(17,17,17),(-25,18,18),(-26,19,19),(12,20,20),(-63,7,7),(-92,8,8)] (0) (5) 1 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
