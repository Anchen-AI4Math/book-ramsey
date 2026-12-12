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

theorem dual0x24 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[24] i j) :
    False := by
  exact Dual.refined hr hf [(2,10,16),(1,10,19),(1,10,20),(1,10,21),(1,15,17),(1,15,18),(1,16,19),(1,16,20),(1,16,21),(1,17,18),(-2,10,10),(-1,16,16)] (0) (0) 1 (by decide +kernel)

theorem dual0x25 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[25] i j) :
    False := by
  exact Dual.refined hr hf [(3,10,15),(6,11,18),(-3,11,11),(1,13,13),(1,14,14),(-3,18,18),(1,19,19),(1,20,20),(3,21,21),(-2,7,7),(-2,8,8)] (0) (-1) 1 (by decide +kernel)

theorem dual0x26 (hr : Reduced a b twelve[0])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor0Full[26] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,15),(6,12,18),(-3,12,12),(1,13,13),(1,14,14),(-3,18,18),(1,19,19),(1,20,20),(3,21,21),(-2,7,7),(-2,8,8)] (0) (-1) 1 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
