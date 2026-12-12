module
public import LeapsInBounds.Proofs.BookRamseyDefectPathOrder
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC200A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC201A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC202A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC203A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC204A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC211LL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC211LR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC211RL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC211RRL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC211RRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC212LL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC212LR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC212RLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC212RLRL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC212RLRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC212RR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC213A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC214A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC222LL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC222LRL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC222LRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC222RL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC222RRLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC222RRLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC222RRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC223A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC224A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC233A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC234A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC244A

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
theorem pass200 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[0] sideB[0]) ac200A = true :=
  verified200A

theorem pass201 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[0] sideB[1]) ac201A = true :=
  verified201A

theorem pass202 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[0] sideB[2]) ac202A = true :=
  verified202A

theorem pass203 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[0] sideB[3]) ac203A = true :=
  verified203A

theorem pass204 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[0] sideB[4]) ac204A = true :=
  verified204A

theorem pass211 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[1] sideB[1]) (.split 0 4868 (.split 1 5648 ac211LL ac211LR) (.split 0 6404 ac211RL (.split 0 5636 ac211RRL ac211RRR))) = true :=
  (show pass twelve[2] survivor2Rows (allowed twelve[2] sideB[1] sideB[1]) (.split 0 4868 (.split 1 5648 ac211LL ac211LR) (.split 0 6404 ac211RL (.split 0 5636 ac211RRL ac211RRR))) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[2] survivor2Rows (put (allowed twelve[2] sideB[1] sideB[1]) 0 [4868]) (.split 1 5648 ac211LL ac211LR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified211LL,verified211LR⟩),(show pass twelve[2] survivor2Rows (dropRow (allowed twelve[2] sideB[1] sideB[1]) 0 4868) (.split 0 6404 ac211RL (.split 0 5636 ac211RRL ac211RRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified211RL,(show pass twelve[2] survivor2Rows (dropRow (dropRow (allowed twelve[2] sideB[1] sideB[1]) 0 4868) 0 6404) (.split 0 5636 ac211RRL ac211RRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified211RRL,verified211RRR⟩)⟩)⟩)

theorem pass212 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[1] sideB[2]) (.split 0 5636 (.split 1 4880 ac212LL ac212LR) (.split 0 4868 (.split 1 5648 ac212RLL (.split 1 4880 ac212RLRL ac212RLRR)) ac212RR)) = true :=
  (show pass twelve[2] survivor2Rows (allowed twelve[2] sideB[1] sideB[2]) (.split 0 5636 (.split 1 4880 ac212LL ac212LR) (.split 0 4868 (.split 1 5648 ac212RLL (.split 1 4880 ac212RLRL ac212RLRR)) ac212RR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[2] survivor2Rows (put (allowed twelve[2] sideB[1] sideB[2]) 0 [5636]) (.split 1 4880 ac212LL ac212LR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified212LL,verified212LR⟩),(show pass twelve[2] survivor2Rows (dropRow (allowed twelve[2] sideB[1] sideB[2]) 0 5636) (.split 0 4868 (.split 1 5648 ac212RLL (.split 1 4880 ac212RLRL ac212RLRR)) ac212RR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[2] survivor2Rows (put (dropRow (allowed twelve[2] sideB[1] sideB[2]) 0 5636) 0 [4868]) (.split 1 5648 ac212RLL (.split 1 4880 ac212RLRL ac212RLRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified212RLL,(show pass twelve[2] survivor2Rows (dropRow (put (dropRow (allowed twelve[2] sideB[1] sideB[2]) 0 5636) 0 [4868]) 1 5648) (.split 1 4880 ac212RLRL ac212RLRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified212RLRL,verified212RLRR⟩)⟩),verified212RR⟩)⟩)

theorem pass213 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[1] sideB[3]) ac213A = true :=
  verified213A

theorem pass214 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[1] sideB[4]) ac214A = true :=
  verified214A

theorem pass222 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[2] sideB[2]) (.split 0 5636 (.split 1 4872 ac222LL (.split 1 5384 ac222LRL ac222LRR)) (.split 0 6404 ac222RL (.split 0 4868 (.split 1 5640 ac222RRLL ac222RRLR) ac222RRR))) = true :=
  (show pass twelve[2] survivor2Rows (allowed twelve[2] sideB[2] sideB[2]) (.split 0 5636 (.split 1 4872 ac222LL (.split 1 5384 ac222LRL ac222LRR)) (.split 0 6404 ac222RL (.split 0 4868 (.split 1 5640 ac222RRLL ac222RRLR) ac222RRR))) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[2] survivor2Rows (put (allowed twelve[2] sideB[2] sideB[2]) 0 [5636]) (.split 1 4872 ac222LL (.split 1 5384 ac222LRL ac222LRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified222LL,(show pass twelve[2] survivor2Rows (dropRow (put (allowed twelve[2] sideB[2] sideB[2]) 0 [5636]) 1 4872) (.split 1 5384 ac222LRL ac222LRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified222LRL,verified222LRR⟩)⟩),(show pass twelve[2] survivor2Rows (dropRow (allowed twelve[2] sideB[2] sideB[2]) 0 5636) (.split 0 6404 ac222RL (.split 0 4868 (.split 1 5640 ac222RRLL ac222RRLR) ac222RRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified222RL,(show pass twelve[2] survivor2Rows (dropRow (dropRow (allowed twelve[2] sideB[2] sideB[2]) 0 5636) 0 6404) (.split 0 4868 (.split 1 5640 ac222RRLL ac222RRLR) ac222RRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[2] survivor2Rows (put (dropRow (dropRow (allowed twelve[2] sideB[2] sideB[2]) 0 5636) 0 6404) 0 [4868]) (.split 1 5640 ac222RRLL ac222RRLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified222RRLL,verified222RRLR⟩),verified222RRR⟩)⟩)⟩)

theorem pass223 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[2] sideB[3]) ac223A = true :=
  verified223A

theorem pass224 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[2] sideB[4]) ac224A = true :=
  verified224A

theorem pass233 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[3] sideB[3]) ac233A = true :=
  verified233A

theorem pass234 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[3] sideB[4]) ac234A = true :=
  verified234A

theorem pass244 : pass twelve[2] survivor2Rows (allowed twelve[2] sideB[4] sideB[4]) ac244A = true :=
  verified244A

theorem tables2 (hr : Reduced a b twelve[2]) :
    ∃ a' b', Reduced (A := A) a' b' twelve[2] ∧
      ∃ z ∈ survivor2Rows, ∀ i, Represents b' i (z.getD i.val 0) := by
  obtain ⟨a',b',i,j,hi,hj,hij,h',ex,ey⟩ :=
    ordered hr (by decide +kernel) sideB rfl rfl (by decide +kernel) (by decide +kernel)
  refine ⟨a',b',h',?_⟩
  obtain ⟨f,hg,hf⟩ := actual_fit h' ex ey
  change i < 5 at hi
  change j < 5 at hj
  have H : ∃ z ∈ survivor2Rows, ∀ i : J, f i = z.getD i.val 0 := by
    interval_cases i <;> interval_cases j <;> try omega
    · exact pass_sound pass200 hf hf.1
    · exact pass_sound pass201 hf hf.1
    · exact pass_sound pass202 hf hf.1
    · exact pass_sound pass203 hf hf.1
    · exact pass_sound pass204 hf hf.1
    · exact pass_sound pass211 hf hf.1
    · exact pass_sound pass212 hf hf.1
    · exact pass_sound pass213 hf hf.1
    · exact pass_sound pass214 hf hf.1
    · exact pass_sound pass222 hf hf.1
    · exact pass_sound pass223 hf hf.1
    · exact pass_sound pass224 hf hf.1
    · exact pass_sound pass233 hf hf.1
    · exact pass_sound pass234 hf hf.1
    · exact pass_sound pass244 hf hf.1
  obtain ⟨z,hz,he⟩ := H
  exact ⟨z,hz,fun i => by rw [← he]; exact hg i⟩

#print axioms tables2
end Project
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
