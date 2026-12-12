module
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP0x0
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP0x1
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP0x2
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP0x3
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP0x4
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP0x5
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP0x6
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP0x7
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP0x8
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP1x0
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP1x1
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP1x2
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP1x3
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP1x4
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP1x5
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP1x6
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP1x7
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP1x8
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP2x0
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP2x1
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP3x0
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP4x0
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator
local instance : NeZero p.n := ⟨by decide⟩
variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}
  {t : Choice}

theorem byLP0 (hr : Reduced a b twelve[0]) {z : List ℕ}
    (hz : z ∈ survivor0Full)
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow z i j) : False := by
  simp only [survivor0Full,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dual0x0 hr hf
  · exact dual0x1 hr hf
  · exact dual0x2 hr hf
  · exact dual0x3 hr hf
  · exact dual0x4 hr hf
  · exact dual0x5 hr hf
  · exact dual0x6 hr hf
  · exact dual0x7 hr hf
  · exact dual0x8 hr hf
  · exact dual0x9 hr hf
  · exact dual0x10 hr hf
  · exact dual0x11 hr hf
  · exact dual0x12 hr hf
  · exact dual0x13 hr hf
  · exact dual0x14 hr hf
  · exact dual0x15 hr hf
  · exact dual0x16 hr hf
  · exact dual0x17 hr hf
  · exact dual0x18 hr hf
  · exact dual0x19 hr hf
  · exact dual0x20 hr hf
  · exact dual0x21 hr hf
  · exact dual0x22 hr hf
  · exact dual0x23 hr hf
  · exact dual0x24 hr hf
  · exact dual0x25 hr hf
  · exact dual0x26 hr hf
#print axioms byLP0

theorem byLP1 (hr : Reduced a b twelve[1]) {z : List ℕ}
    (hz : z ∈ survivor1Full)
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow z i j) : False := by
  simp only [survivor1Full,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dual1x0 hr hf
  · exact dual1x1 hr hf
  · exact dual1x2 hr hf
  · exact dual1x3 hr hf
  · exact dual1x4 hr hf
  · exact dual1x5 hr hf
  · exact dual1x6 hr hf
  · exact dual1x7 hr hf
  · exact dual1x8 hr hf
  · exact dual1x9 hr hf
  · exact dual1x10 hr hf
  · exact dual1x11 hr hf
  · exact dual1x12 hr hf
  · exact dual1x13 hr hf
  · exact dual1x14 hr hf
  · exact dual1x15 hr hf
  · exact dual1x16 hr hf
  · exact dual1x17 hr hf
  · exact dual1x18 hr hf
  · exact dual1x19 hr hf
  · exact dual1x20 hr hf
  · exact dual1x21 hr hf
  · exact dual1x22 hr hf
  · exact dual1x23 hr hf
  · exact dual1x24 hr hf
  · exact dual1x25 hr hf
  · exact dual1x26 hr hf
#print axioms byLP1

theorem byLP2 (hr : Reduced a b twelve[2]) {z : List ℕ}
    (hz : z ∈ survivor2Full)
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow z i j) : False := by
  simp only [survivor2Full,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact dual2x0 hr hf
  · exact dual2x1 hr hf
  · exact dual2x2 hr hf
  · exact dual2x3 hr hf
  · exact dual2x4 hr hf
#print axioms byLP2

theorem byLP3 (hr : Reduced a b twelve[3]) {z : List ℕ}
    (hz : z ∈ survivor3Full)
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow z i j) : False := by
  simp only [survivor3Full,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl
  · exact dual3x0 hr hf
#print axioms byLP3

theorem byLP4 (hr : Reduced a b twelve[4]) {z : List ℕ}
    (hz : z ∈ survivor4Full)
    (hf : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow z i j) : False := by
  simp only [survivor4Full,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact dual4x0 hr hf
  · exact dual4x1 hr hf
#print axioms byLP4
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
