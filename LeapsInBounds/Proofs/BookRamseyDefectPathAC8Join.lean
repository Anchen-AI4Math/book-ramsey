module
public import LeapsInBounds.Proofs.BookRamseyDefectPathOrder
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC800A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC801A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC802A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC803A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC804A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC810A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC811LL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC811LRL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC811LRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC811RLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC811RLRL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC811RLRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC811RR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC812A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC813A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC814A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC820L
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC820R
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC821LL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC821LR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC821RLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC821RLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC821RR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC822A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC823A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC824A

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
theorem pass800 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[0] sideB[0]) ac800A = true :=
  verified800A

theorem pass801 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[0] sideB[1]) ac801A = true :=
  verified801A

theorem pass802 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[0] sideB[2]) ac802A = true :=
  verified802A

theorem pass803 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[0] sideB[3]) ac803A = true :=
  verified803A

theorem pass804 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[0] sideB[4]) ac804A = true :=
  verified804A

theorem pass810 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[1] sideB[0]) ac810A = true :=
  verified810A

theorem pass811 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[1] sideB[1]) (.split 4 4352 (.split 0 5636 ac811LL (.split 0 4868 ac811LRL ac811LRR)) (.split 4 4608 (.split 0 4868 ac811RLL (.split 0 6404 ac811RLRL ac811RLRR)) ac811RR)) = true :=
  (show pass twelve[8] survivor8Rows (allowed twelve[8] sideF[1] sideB[1]) (.split 4 4352 (.split 0 5636 ac811LL (.split 0 4868 ac811LRL ac811LRR)) (.split 4 4608 (.split 0 4868 ac811RLL (.split 0 6404 ac811RLRL ac811RLRR)) ac811RR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[8] survivor8Rows (put (allowed twelve[8] sideF[1] sideB[1]) 4 [4352]) (.split 0 5636 ac811LL (.split 0 4868 ac811LRL ac811LRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified811LL,(show pass twelve[8] survivor8Rows (dropRow (put (allowed twelve[8] sideF[1] sideB[1]) 4 [4352]) 0 5636) (.split 0 4868 ac811LRL ac811LRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified811LRL,verified811LRR⟩)⟩),(show pass twelve[8] survivor8Rows (dropRow (allowed twelve[8] sideF[1] sideB[1]) 4 4352) (.split 4 4608 (.split 0 4868 ac811RLL (.split 0 6404 ac811RLRL ac811RLRR)) ac811RR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[8] survivor8Rows (put (dropRow (allowed twelve[8] sideF[1] sideB[1]) 4 4352) 4 [4608]) (.split 0 4868 ac811RLL (.split 0 6404 ac811RLRL ac811RLRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified811RLL,(show pass twelve[8] survivor8Rows (dropRow (put (dropRow (allowed twelve[8] sideF[1] sideB[1]) 4 4352) 4 [4608]) 0 4868) (.split 0 6404 ac811RLRL ac811RLRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified811RLRL,verified811RLRR⟩)⟩),verified811RR⟩)⟩)

theorem pass812 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[1] sideB[2]) ac812A = true :=
  verified812A

theorem pass813 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[1] sideB[3]) ac813A = true :=
  verified813A

theorem pass814 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[1] sideB[4]) ac814A = true :=
  verified814A

theorem pass820 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[2] sideB[0]) (.split 4 4352 ac820L ac820R) = true :=
  (show pass twelve[8] survivor8Rows (allowed twelve[8] sideF[2] sideB[0]) (.split 4 4352 ac820L ac820R) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified820L,verified820R⟩)

theorem pass821 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[2] sideB[1]) (.split 4 4352 (.split 0 5634 ac821LL ac821LR) (.split 4 4608 (.split 0 6402 ac821RLL ac821RLR) ac821RR)) = true :=
  (show pass twelve[8] survivor8Rows (allowed twelve[8] sideF[2] sideB[1]) (.split 4 4352 (.split 0 5634 ac821LL ac821LR) (.split 4 4608 (.split 0 6402 ac821RLL ac821RLR) ac821RR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[8] survivor8Rows (put (allowed twelve[8] sideF[2] sideB[1]) 4 [4352]) (.split 0 5634 ac821LL ac821LR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified821LL,verified821LR⟩),(show pass twelve[8] survivor8Rows (dropRow (allowed twelve[8] sideF[2] sideB[1]) 4 4352) (.split 4 4608 (.split 0 6402 ac821RLL ac821RLR) ac821RR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[8] survivor8Rows (put (dropRow (allowed twelve[8] sideF[2] sideB[1]) 4 4352) 4 [4608]) (.split 0 6402 ac821RLL ac821RLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified821RLL,verified821RLR⟩),verified821RR⟩)⟩)

theorem pass822 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[2] sideB[2]) ac822A = true :=
  verified822A

theorem pass823 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[2] sideB[3]) ac823A = true :=
  verified823A

theorem pass824 : pass twelve[8] survivor8Rows (allowed twelve[8] sideF[2] sideB[4]) ac824A = true :=
  verified824A

theorem tables8 {x y : List ℕ} (hr : Reduced a b twelve[8])
    (hx : x ∈ sideGraphs twelve[8] l) (hy : y ∈ sideGraphs twelve[8] r)
    (ex : Matches (localRow b l) x) (ey : Matches (localRow b r) y) :
    ∃ z ∈ survivor8Rows, ∀ i, Represents b i (z.getD i.val 0) := by
  obtain ⟨f,hg,hf⟩ := actual_fit hr ex ey
  change x ∈ [sideF[0],sideF[1],sideF[2]] at hx
  change y ∈ [sideB[0],sideB[1],sideB[2],sideB[3],sideB[4]] at hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  have H : ∃ z ∈ survivor8Rows, ∀ i : J, f i = z.getD i.val 0 := by
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact pass_sound pass800 hf hf.1
    · exact pass_sound pass801 hf hf.1
    · exact pass_sound pass802 hf hf.1
    · exact pass_sound pass803 hf hf.1
    · exact pass_sound pass804 hf hf.1
    · exact pass_sound pass810 hf hf.1
    · exact pass_sound pass811 hf hf.1
    · exact pass_sound pass812 hf hf.1
    · exact pass_sound pass813 hf hf.1
    · exact pass_sound pass814 hf hf.1
    · exact pass_sound pass820 hf hf.1
    · exact pass_sound pass821 hf hf.1
    · exact pass_sound pass822 hf hf.1
    · exact pass_sound pass823 hf hf.1
    · exact pass_sound pass824 hf hf.1
  obtain ⟨z,hz,he⟩ := H
  exact ⟨z,hz,fun i => by rw [← he]; exact hg i⟩

#print axioms tables8
end Project
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
