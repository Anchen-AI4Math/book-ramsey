module
public import LeapsInBounds.Proofs.BookRamseyDefectPathLPCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator
local instance : NeZero p.n := ⟨by decide⟩

open Dual
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384
variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}
  {t : Choice}

theorem byLP8 (hr : Reduced a b twelve[8]) {z : List ℕ}
    (hz : z ∈ survivor8Full)
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow z i j) : False := by
  simp only [survivor8Full,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl
  · exact Dual.exclude hr hf [(9, 9, 10), (36, 9, 15), (3, 9, 18), (12, 9, 20), (3, 9, 21), (15, 10, 11), (21, 10, 15), (6, 10, 20), (12, 11, 12), (9, 11, 15), (12, 11, 16), (3, 11, 7), (27, 12, 14), (3, 12, 15), (12, 12, 17), (12, 12, 8), (12, 14, 17), (3, 15, 16), (3, 15, 18), (6, 15, 20), (15, 15, 21), (12, 16, 19), (12, 16, 8), (12, 17, 18), (12, 17, 7), (12, 20, 7), (3, 20, 8), (9, 21, 8), (-12, 9, 9), (-6, 10, 10), (-9, 12, 12), (12, 13, 13), (-26, 15, 15), (-8, 16, 16), (-5, 17, 17), (4, 18, 18), (1, 19, 19), (-8, 20, 20), (7, 21, 21), (-3, 7, 7), (-15, 8, 8)] 0 (by decide +kernel)
#print axioms byLP8

theorem byLP6 (hr : Reduced a b twelve[6]) {z : List ℕ}
    (hz : z ∈ survivor6Full)
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow z i j) : False := by
  simp only [survivor6Full,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact Dual.exclude hr hf [(1, 9, 15), (1, 9, 17), (1, 9, 18), (1, 9, 20), (1, 9, 21), (1, 16, 19), (-2, 9, 9)] 0 (by decide +kernel)
  · exact Dual.exclude hr hf [(3, 9, 11), (6, 9, 13), (9, 10, 11), (9, 11, 12), (6, 11, 14), (3, 11, 15), (3, 11, 16), (9, 11, 7), (3, 11, 8), (6, 12, 16), (6, 13, 8), (12, 14, 16), (6, 14, 19), (9, 15, 17), (9, 15, 18), (6, 16, 19), (6, 16, 20), (6, 16, 7), (12, 17, 18), (-9, 11, 11), (-6, 14, 14), (-4, 15, 15), (-13, 16, 16), (-4, 17, 17), (-4, 18, 18), (-1, 19, 19), (5, 20, 20), (5, 21, 21)] 0 (by decide +kernel)
  · exact Dual.exclude hr hf [(3, 9, 10), (3, 9, 18), (3, 10, 18), (3, 11, 12), (3, 11, 20), (3, 12, 20), (3, 13, 7), (3, 14, 17), (3, 14, 18), (3, 17, 18), (3, 17, 8), (3, 18, 8), (1, 13, 13), (1, 14, 14), (-3, 17, 17), (-6, 18, 18), (1, 19, 19), (-2, 20, 20), (3, 21, 21), (-2, 7, 7), (-2, 8, 8)] 0 (by decide +kernel)
#print axioms byLP6
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
