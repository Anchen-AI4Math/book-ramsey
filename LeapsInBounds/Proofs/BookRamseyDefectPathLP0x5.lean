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

theorem dual0x15 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[15] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,11),(3,9,16),(3,9,18),(4,9,21),(3,10,15),(2,10,21),(5,11,17),(3,11,18),(4,11,7),(4,11,8),(1,12,16),(2,12,17),(3,12,7),(3,12,8),(2,15,21),(5,16,21),(5,17,18),(9,17,7),(9,17,8),(4,18,7),(4,18,8),(3,7,8),(-2,9,9),(1,10,10),(-3,11,11),(3,15,15),(-3,17,17),(-1,18,18),(2,19,19),(2,20,20),(2,21,21),(-10,7,7),(-10,8,8)] (0) (3) 1 (by decide +kernel)

theorem dual0x16 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[16] i j) :
    False := by
  exact Dual.refined hr hf [(1,15,17),(1,16,19),(1,17,18),(1,17,20),(1,17,21),(-1,17,17)] (0) (0) 1 (by decide +kernel)

theorem dual0x17 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[17] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,20),(6,10,11),(15,10,15),(15,10,18),(3,10,21),(3,10,7),(3,10,8),(12,11,15),(15,11,18),(3,11,21),(3,11,8),(3,12,13),(15,12,17),(15,12,20),(12,12,21),(3,12,8),(3,13,16),(9,13,17),(6,13,20),(3,13,8),(9,14,19),(3,14,8),(30,15,18),(6,15,7),(12,16,19),(18,17,20),(3,17,21),(3,17,8),(3,18,7),(6,19,21),(3,9,9),(-15,10,10),(-12,11,11),(-12,12,12),(-13,15,15),(2,16,16),(-4,17,17),(-13,18,18),(-1,19,19),(2,20,20),(5,21,21),(-3,8,8)] (0) (-3) 1 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
