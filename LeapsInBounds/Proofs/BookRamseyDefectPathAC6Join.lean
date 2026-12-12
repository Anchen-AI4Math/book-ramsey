module
public import LeapsInBounds.Proofs.BookRamseyDefectPathOrder
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC600A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC601LL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC601LR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC601RLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC601RLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC601RR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC602A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC603A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC604A

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

namespace Project
theorem pass600 : pass twelve[6] survivor6Rows (allowed twelve[6] sideE[0] sideB[0]) ac600A = true :=
  verified600A

theorem pass601 : pass twelve[6] survivor6Rows (allowed twelve[6] sideE[0] sideB[1]) (.split 4 4352 (.split 0 4866 ac601LL ac601LR) (.split 4 4608 (.split 0 4866 ac601RLL ac601RLR) ac601RR)) = true :=
  (show pass twelve[6] survivor6Rows (allowed twelve[6] sideE[0] sideB[1]) (.split 4 4352 (.split 0 4866 ac601LL ac601LR) (.split 4 4608 (.split 0 4866 ac601RLL ac601RLR) ac601RR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[6] survivor6Rows (put (allowed twelve[6] sideE[0] sideB[1]) 4 [4352]) (.split 0 4866 ac601LL ac601LR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified601LL,verified601LR⟩),(show pass twelve[6] survivor6Rows (dropRow (allowed twelve[6] sideE[0] sideB[1]) 4 4352) (.split 4 4608 (.split 0 4866 ac601RLL ac601RLR) ac601RR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[6] survivor6Rows (put (dropRow (allowed twelve[6] sideE[0] sideB[1]) 4 4352) 4 [4608]) (.split 0 4866 ac601RLL ac601RLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified601RLL,verified601RLR⟩),verified601RR⟩)⟩)

theorem pass602 : pass twelve[6] survivor6Rows (allowed twelve[6] sideE[0] sideB[2]) ac602A = true :=
  verified602A

theorem pass603 : pass twelve[6] survivor6Rows (allowed twelve[6] sideE[0] sideB[3]) ac603A = true :=
  verified603A

theorem pass604 : pass twelve[6] survivor6Rows (allowed twelve[6] sideE[0] sideB[4]) ac604A = true :=
  verified604A

theorem tables6 {x y : List ℕ} (hr : Reduced a b twelve[6])
    (hx : x ∈ sideGraphs twelve[6] l) (hy : y ∈ sideGraphs twelve[6] r)
    (ex : Matches (localRow b l) x) (ey : Matches (localRow b r) y) :
    ∃ z ∈ survivor6Rows, ∀ i, Represents b i (z.getD i.val 0) := by
  obtain ⟨f,hg,hf⟩ := actual_fit hr ex ey
  change x ∈ [sideE[0]] at hx
  change y ∈ [sideB[0],sideB[1],sideB[2],sideB[3],sideB[4]] at hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  have H : ∃ z ∈ survivor6Rows, ∀ i : J, f i = z.getD i.val 0 := by
    rcases hx with rfl; rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact pass_sound pass600 hf hf.1
    · exact pass_sound pass601 hf hf.1
    · exact pass_sound pass602 hf hf.1
    · exact pass_sound pass603 hf hf.1
    · exact pass_sound pass604 hf hf.1
  obtain ⟨z,hz,he⟩ := H
  exact ⟨z,hz,fun i => by rw [← he]; exact hg i⟩

#print axioms tables6
end Project
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
