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

theorem dual1x24 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[24] i j) :
    False := by
  exact Dual.refined hr hf [(6,10,16),(3,10,19),(3,10,20),(3,10,21),(3,11,16),(3,11,19),(3,13,15),(3,13,17),(3,14,15),(3,14,17),(6,15,17),(3,15,7),(3,16,19),(3,16,21),(3,17,7),(3,19,8),(3,20,8),(-6,10,10),(-3,11,11),(-4,15,15),(-4,16,16),(-4,17,17),(2,18,18),(-1,19,19),(2,20,20),(-1,21,21)] (0) (-3) 0 (by decide +kernel)

theorem dual1x25 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[25] i j) :
    False := by
  exact Dual.refined hr hf [(2,9,16),(1,9,20),(5,10,15),(1,10,19),(8,11,18),(2,12,17),(1,13,16),(1,14,15),(1,21,7),(1,21,8),(-3,11,11),(1,13,13),(1,14,14),(-3,18,18),(1,19,19),(1,20,20),(6,21,21),(-6,7,7),(-6,8,8)] (0) (0) 0 (by decide +kernel)

theorem dual1x26 (hr : Reduced a b twelve[1])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor1Full[26] i j) :
    False := by
  exact Dual.refined hr hf [(2,9,15),(1,9,19),(5,10,16),(1,10,20),(8,11,17),(2,12,18),(1,13,15),(1,14,16),(1,21,7),(1,21,8),(-3,11,11),(1,13,13),(1,14,14),(-3,17,17),(1,19,19),(1,20,20),(6,21,21),(-6,7,7),(-6,8,8)] (0) (0) 0 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
