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

theorem dual2x3 (hr : Reduced a b twelve[2])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor2Full[3] i j) :
    False := by
  exact Dual.refined hr hf [(1,15,16),(1,15,7),(1,16,19),(1,16,21),(2,16,7),(1,17,18),(1,17,20),(1,18,20),(1,19,7),(1,21,7),(-1,16,16),(-2,7,7)] (0) (0) 0 (by decide +kernel)

theorem dual2x4 (hr : Reduced a b twelve[2])
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow survivor2Full[4] i j) :
    False := by
  exact Dual.refined hr hf [(3,9,13),(3,9,16),(3,10,15),(3,10,19),(3,11,18),(3,12,17),(3,13,16),(3,14,8),(3,15,19),(3,20,8),(-3,10,10),(-3,11,11),(2,13,13),(2,14,14),(-3,16,16),(-3,17,17),(2,19,19),(2,20,20),(12,21,21),(-4,7,7),(-10,8,8)] (0) (0) 0 (by decide +kernel)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
