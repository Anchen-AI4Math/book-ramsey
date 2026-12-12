module
public import LeapsInBounds.Proofs.BookRamseyDefectPathOrder
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC400A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC401A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC402L
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC402R
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC403A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC404A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC405A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC411A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC412A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC413A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC414A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC415A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC422LL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC422LR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC422RLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC422RLRL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC422RLRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC422RR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC423L
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC423RL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC423RR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC424A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC425A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC433A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC434A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC435A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC444A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC445A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC455A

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
theorem pass400 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[0] sideC[0]) ac400A = true :=
  verified400A

theorem pass401 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[0] sideC[1]) ac401A = true :=
  verified401A

theorem pass402 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[0] sideC[2]) (.split 0 5640 ac402L ac402R) = true :=
  (show pass twelve[4] survivor4Rows (allowed twelve[4] sideC[0] sideC[2]) (.split 0 5640 ac402L ac402R) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified402L,verified402R⟩)

theorem pass403 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[0] sideC[3]) ac403A = true :=
  verified403A

theorem pass404 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[0] sideC[4]) ac404A = true :=
  verified404A

theorem pass405 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[0] sideC[5]) ac405A = true :=
  verified405A

theorem pass411 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[1] sideC[1]) ac411A = true :=
  verified411A

theorem pass412 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[1] sideC[2]) ac412A = true :=
  verified412A

theorem pass413 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[1] sideC[3]) ac413A = true :=
  verified413A

theorem pass414 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[1] sideC[4]) ac414A = true :=
  verified414A

theorem pass415 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[1] sideC[5]) ac415A = true :=
  verified415A

theorem pass422 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[2] sideC[2]) (.split 0 5380 (.split 1 4880 ac422LL ac422LR) (.split 0 5636 (.split 1 4880 ac422RLL (.split 1 6416 ac422RLRL ac422RLRR)) ac422RR)) = true :=
  (show pass twelve[4] survivor4Rows (allowed twelve[4] sideC[2] sideC[2]) (.split 0 5380 (.split 1 4880 ac422LL ac422LR) (.split 0 5636 (.split 1 4880 ac422RLL (.split 1 6416 ac422RLRL ac422RLRR)) ac422RR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[4] survivor4Rows (put (allowed twelve[4] sideC[2] sideC[2]) 0 [5380]) (.split 1 4880 ac422LL ac422LR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified422LL,verified422LR⟩),(show pass twelve[4] survivor4Rows (dropRow (allowed twelve[4] sideC[2] sideC[2]) 0 5380) (.split 0 5636 (.split 1 4880 ac422RLL (.split 1 6416 ac422RLRL ac422RLRR)) ac422RR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[4] survivor4Rows (put (dropRow (allowed twelve[4] sideC[2] sideC[2]) 0 5380) 0 [5636]) (.split 1 4880 ac422RLL (.split 1 6416 ac422RLRL ac422RLRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified422RLL,(show pass twelve[4] survivor4Rows (dropRow (put (dropRow (allowed twelve[4] sideC[2] sideC[2]) 0 5380) 0 [5636]) 1 4880) (.split 1 6416 ac422RLRL ac422RLRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified422RLRL,verified422RLRR⟩)⟩),verified422RR⟩)⟩)

theorem pass423 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[2] sideC[3]) (.split 0 6404 ac423L (.split 0 5636 ac423RL ac423RR)) = true :=
  (show pass twelve[4] survivor4Rows (allowed twelve[4] sideC[2] sideC[3]) (.split 0 6404 ac423L (.split 0 5636 ac423RL ac423RR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified423L,(show pass twelve[4] survivor4Rows (dropRow (allowed twelve[4] sideC[2] sideC[3]) 0 6404) (.split 0 5636 ac423RL ac423RR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified423RL,verified423RR⟩)⟩)

theorem pass424 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[2] sideC[4]) ac424A = true :=
  verified424A

theorem pass425 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[2] sideC[5]) ac425A = true :=
  verified425A

theorem pass433 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[3] sideC[3]) ac433A = true :=
  verified433A

theorem pass434 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[3] sideC[4]) ac434A = true :=
  verified434A

theorem pass435 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[3] sideC[5]) ac435A = true :=
  verified435A

theorem pass444 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[4] sideC[4]) ac444A = true :=
  verified444A

theorem pass445 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[4] sideC[5]) ac445A = true :=
  verified445A

theorem pass455 : pass twelve[4] survivor4Rows (allowed twelve[4] sideC[5] sideC[5]) ac455A = true :=
  verified455A

theorem tables4 (hr : Reduced a b twelve[4]) :
    ∃ a' b', Reduced (A := A) a' b' twelve[4] ∧
      ∃ z ∈ survivor4Rows, ∀ i, Represents b' i (z.getD i.val 0) := by
  obtain ⟨a',b',i,j,hi,hj,hij,h',ex,ey⟩ :=
    ordered hr (by decide +kernel) sideC rfl rfl (by decide +kernel) (by decide +kernel)
  refine ⟨a',b',h',?_⟩
  obtain ⟨f,hg,hf⟩ := actual_fit h' ex ey
  change i < 6 at hi
  change j < 6 at hj
  have H : ∃ z ∈ survivor4Rows, ∀ i : J, f i = z.getD i.val 0 := by
    interval_cases i <;> interval_cases j <;> try omega
    · exact pass_sound pass400 hf hf.1
    · exact pass_sound pass401 hf hf.1
    · exact pass_sound pass402 hf hf.1
    · exact pass_sound pass403 hf hf.1
    · exact pass_sound pass404 hf hf.1
    · exact pass_sound pass405 hf hf.1
    · exact pass_sound pass411 hf hf.1
    · exact pass_sound pass412 hf hf.1
    · exact pass_sound pass413 hf hf.1
    · exact pass_sound pass414 hf hf.1
    · exact pass_sound pass415 hf hf.1
    · exact pass_sound pass422 hf hf.1
    · exact pass_sound pass423 hf hf.1
    · exact pass_sound pass424 hf hf.1
    · exact pass_sound pass425 hf hf.1
    · exact pass_sound pass433 hf hf.1
    · exact pass_sound pass434 hf hf.1
    · exact pass_sound pass435 hf hf.1
    · exact pass_sound pass444 hf hf.1
    · exact pass_sound pass445 hf hf.1
    · exact pass_sound pass455 hf hf.1
  obtain ⟨z,hz,he⟩ := H
  exact ⟨z,hz,fun i => by rw [← he]; exact hg i⟩

#print axioms tables4
end Project
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
