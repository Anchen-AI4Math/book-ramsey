module
public import LeapsInBounds.Proofs.BookRamseyDefectPathOrder
public import LeapsInBounds.Proofs.BookRamseyDefectPathSurvivor5
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC500A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC501A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC502L
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC502RL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC502RR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC503A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC504A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC511A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC512L
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC512R
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC513A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC514A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC522L
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC522RL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC522RR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC523A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC524A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC533A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC534A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC544A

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
theorem pass500 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[0] sideD[0]) ac500A = true :=
  verified500A

theorem pass501 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[0] sideD[1]) ac501A = true :=
  verified501A

theorem pass502 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[0] sideD[2]) (.split 0 6404 ac502L (.split 0 5636 ac502RL ac502RR)) = true :=
  (show pass twelve[5] survivor5Rows (allowed twelve[5] sideD[0] sideD[2]) (.split 0 6404 ac502L (.split 0 5636 ac502RL ac502RR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified502L,(show pass twelve[5] survivor5Rows (dropRow (allowed twelve[5] sideD[0] sideD[2]) 0 6404) (.split 0 5636 ac502RL ac502RR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified502RL,verified502RR⟩)⟩)

theorem pass503 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[0] sideD[3]) ac503A = true :=
  verified503A

theorem pass504 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[0] sideD[4]) ac504A = true :=
  verified504A

theorem pass511 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[1] sideD[1]) ac511A = true :=
  verified511A

theorem pass512 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[1] sideD[2]) (.split 0 7172 ac512L ac512R) = true :=
  (show pass twelve[5] survivor5Rows (allowed twelve[5] sideD[1] sideD[2]) (.split 0 7172 ac512L ac512R) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified512L,verified512R⟩)

theorem pass513 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[1] sideD[3]) ac513A = true :=
  verified513A

theorem pass514 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[1] sideD[4]) ac514A = true :=
  verified514A

theorem pass522 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[2] sideD[2]) (.split 0 6404 ac522L (.split 0 5636 ac522RL ac522RR)) = true :=
  (show pass twelve[5] survivor5Rows (allowed twelve[5] sideD[2] sideD[2]) (.split 0 6404 ac522L (.split 0 5636 ac522RL ac522RR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified522L,(show pass twelve[5] survivor5Rows (dropRow (allowed twelve[5] sideD[2] sideD[2]) 0 6404) (.split 0 5636 ac522RL ac522RR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified522RL,verified522RR⟩)⟩)

theorem pass523 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[2] sideD[3]) ac523A = true :=
  verified523A

theorem pass524 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[2] sideD[4]) ac524A = true :=
  verified524A

theorem pass533 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[3] sideD[3]) ac533A = true :=
  verified533A

theorem pass534 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[3] sideD[4]) ac534A = true :=
  verified534A

theorem pass544 : pass twelve[5] survivor5Rows (allowed twelve[5] sideD[4] sideD[4]) ac544A = true :=
  verified544A

theorem tables5 (hr : Reduced a b twelve[5]) :
    ∃ a' b', Reduced (A := A) a' b' twelve[5] ∧
      ∃ z ∈ survivor5Rows, ∀ i, Represents b' i (z.getD i.val 0) := by
  obtain ⟨a',b',i,j,hi,hj,hij,h',ex,ey⟩ :=
    ordered hr (by decide +kernel) sideD rfl rfl (by decide +kernel) (by decide +kernel)
  refine ⟨a',b',h',?_⟩
  obtain ⟨f,hg,hf⟩ := actual_fit h' ex ey
  change i < 5 at hi
  change j < 5 at hj
  have H : ∃ z ∈ survivor5Rows, ∀ i : J, f i = z.getD i.val 0 := by
    interval_cases i <;> interval_cases j <;> try omega
    · exact pass_sound pass500 hf hf.1
    · exact pass_sound pass501 hf hf.1
    · exact pass_sound pass502 hf hf.1
    · exact pass_sound pass503 hf hf.1
    · exact pass_sound pass504 hf hf.1
    · exact pass_sound pass511 hf hf.1
    · exact pass_sound pass512 hf hf.1
    · exact pass_sound pass513 hf hf.1
    · exact pass_sound pass514 hf hf.1
    · exact pass_sound pass522 hf hf.1
    · exact pass_sound pass523 hf hf.1
    · exact pass_sound pass524 hf hf.1
    · exact pass_sound pass533 hf hf.1
    · exact pass_sound pass534 hf hf.1
    · exact pass_sound pass544 hf hf.1
  obtain ⟨z,hz,he⟩ := H
  exact ⟨z,hz,fun i => by rw [← he]; exact hg i⟩

#print axioms tables5
end Project

theorem exclude5 (hr : Reduced a b twelve[5]) : False := by
  obtain ⟨a',b',h',z,hz,hf⟩ := Project.tables5 hr
  exact Project.survivor5 h' hz hf

#print axioms exclude5
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
