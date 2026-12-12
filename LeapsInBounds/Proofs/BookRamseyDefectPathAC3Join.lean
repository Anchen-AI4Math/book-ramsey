module
public import LeapsInBounds.Proofs.BookRamseyDefectPathOrder
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC300A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC301A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC302A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC303A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC304A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC305A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC310A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC311A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC312L
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC312RL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC312RRLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC312RRLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC312RRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC313L
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC313RL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC313RR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC314A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC315A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC320A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC321A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC322LL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC322LR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC322RLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC322RLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC322RRL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC322RRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC323A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC324A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC325A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC330A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC331A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC332A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC333A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC334A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC335A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC340A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC341A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC342A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC343A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC344A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC345A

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
theorem pass300 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[0] sideC[0]) ac300A = true :=
  verified300A

theorem pass301 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[0] sideC[1]) ac301A = true :=
  verified301A

theorem pass302 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[0] sideC[2]) ac302A = true :=
  verified302A

theorem pass303 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[0] sideC[3]) ac303A = true :=
  verified303A

theorem pass304 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[0] sideC[4]) ac304A = true :=
  verified304A

theorem pass305 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[0] sideC[5]) ac305A = true :=
  verified305A

theorem pass310 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[1] sideC[0]) ac310A = true :=
  verified310A

theorem pass311 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[1] sideC[1]) ac311A = true :=
  verified311A

theorem pass312 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[1] sideC[2]) (.split 0 5636 ac312L (.split 0 5380 ac312RL (.split 0 4868 (.split 1 5648 ac312RRLL ac312RRLR) ac312RRR))) = true :=
  (show pass twelve[3] survivor3Rows (allowed twelve[3] sideB[1] sideC[2]) (.split 0 5636 ac312L (.split 0 5380 ac312RL (.split 0 4868 (.split 1 5648 ac312RRLL ac312RRLR) ac312RRR))) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified312L,(show pass twelve[3] survivor3Rows (dropRow (allowed twelve[3] sideB[1] sideC[2]) 0 5636) (.split 0 5380 ac312RL (.split 0 4868 (.split 1 5648 ac312RRLL ac312RRLR) ac312RRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified312RL,(show pass twelve[3] survivor3Rows (dropRow (dropRow (allowed twelve[3] sideB[1] sideC[2]) 0 5636) 0 5380) (.split 0 4868 (.split 1 5648 ac312RRLL ac312RRLR) ac312RRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[3] survivor3Rows (put (dropRow (dropRow (allowed twelve[3] sideB[1] sideC[2]) 0 5636) 0 5380) 0 [4868]) (.split 1 5648 ac312RRLL ac312RRLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified312RRLL,verified312RRLR⟩),verified312RRR⟩)⟩)⟩)

theorem pass313 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[1] sideC[3]) (.split 0 4868 ac313L (.split 0 6404 ac313RL ac313RR)) = true :=
  (show pass twelve[3] survivor3Rows (allowed twelve[3] sideB[1] sideC[3]) (.split 0 4868 ac313L (.split 0 6404 ac313RL ac313RR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified313L,(show pass twelve[3] survivor3Rows (dropRow (allowed twelve[3] sideB[1] sideC[3]) 0 4868) (.split 0 6404 ac313RL ac313RR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified313RL,verified313RR⟩)⟩)

theorem pass314 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[1] sideC[4]) ac314A = true :=
  verified314A

theorem pass315 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[1] sideC[5]) ac315A = true :=
  verified315A

theorem pass320 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[2] sideC[0]) ac320A = true :=
  verified320A

theorem pass321 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[2] sideC[1]) ac321A = true :=
  verified321A

theorem pass322 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[2] sideC[2]) (.split 0 5636 (.split 1 4872 ac322LL ac322LR) (.split 0 6404 (.split 1 5384 ac322RLL ac322RLR) (.split 0 5380 ac322RRL ac322RRR))) = true :=
  (show pass twelve[3] survivor3Rows (allowed twelve[3] sideB[2] sideC[2]) (.split 0 5636 (.split 1 4872 ac322LL ac322LR) (.split 0 6404 (.split 1 5384 ac322RLL ac322RLR) (.split 0 5380 ac322RRL ac322RRR))) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[3] survivor3Rows (put (allowed twelve[3] sideB[2] sideC[2]) 0 [5636]) (.split 1 4872 ac322LL ac322LR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified322LL,verified322LR⟩),(show pass twelve[3] survivor3Rows (dropRow (allowed twelve[3] sideB[2] sideC[2]) 0 5636) (.split 0 6404 (.split 1 5384 ac322RLL ac322RLR) (.split 0 5380 ac322RRL ac322RRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[3] survivor3Rows (put (dropRow (allowed twelve[3] sideB[2] sideC[2]) 0 5636) 0 [6404]) (.split 1 5384 ac322RLL ac322RLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified322RLL,verified322RLR⟩),(show pass twelve[3] survivor3Rows (dropRow (dropRow (allowed twelve[3] sideB[2] sideC[2]) 0 5636) 0 6404) (.split 0 5380 ac322RRL ac322RRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified322RRL,verified322RRR⟩)⟩)⟩)

theorem pass323 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[2] sideC[3]) ac323A = true :=
  verified323A

theorem pass324 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[2] sideC[4]) ac324A = true :=
  verified324A

theorem pass325 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[2] sideC[5]) ac325A = true :=
  verified325A

theorem pass330 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[3] sideC[0]) ac330A = true :=
  verified330A

theorem pass331 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[3] sideC[1]) ac331A = true :=
  verified331A

theorem pass332 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[3] sideC[2]) ac332A = true :=
  verified332A

theorem pass333 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[3] sideC[3]) ac333A = true :=
  verified333A

theorem pass334 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[3] sideC[4]) ac334A = true :=
  verified334A

theorem pass335 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[3] sideC[5]) ac335A = true :=
  verified335A

theorem pass340 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[4] sideC[0]) ac340A = true :=
  verified340A

theorem pass341 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[4] sideC[1]) ac341A = true :=
  verified341A

theorem pass342 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[4] sideC[2]) ac342A = true :=
  verified342A

theorem pass343 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[4] sideC[3]) ac343A = true :=
  verified343A

theorem pass344 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[4] sideC[4]) ac344A = true :=
  verified344A

theorem pass345 : pass twelve[3] survivor3Rows (allowed twelve[3] sideB[4] sideC[5]) ac345A = true :=
  verified345A

theorem tables3 (hr : Reduced a b twelve[3]) :
    ∃ a' b', Reduced (A := A) a' b' twelve[3] ∧
      ∃ z ∈ survivor3Rows, ∀ i, Represents b' i (z.getD i.val 0) := by
  obtain ⟨b',x,y,h',hx,hy,ex,ey⟩ := normal_sides (by decide +kernel) hr
  refine ⟨a,b',h',?_⟩
  obtain ⟨f,hg,hf⟩ := actual_fit h' ex ey
  change x ∈ [sideB[0],sideB[1],sideB[2],sideB[3],sideB[4]] at hx
  change y ∈ [sideC[0],sideC[1],sideC[2],sideC[3],sideC[4],sideC[5]] at hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  have H : ∃ z ∈ survivor3Rows, ∀ i : J, f i = z.getD i.val 0 := by
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pass_sound pass300 hf hf.1
    · exact pass_sound pass301 hf hf.1
    · exact pass_sound pass302 hf hf.1
    · exact pass_sound pass303 hf hf.1
    · exact pass_sound pass304 hf hf.1
    · exact pass_sound pass305 hf hf.1
    · exact pass_sound pass310 hf hf.1
    · exact pass_sound pass311 hf hf.1
    · exact pass_sound pass312 hf hf.1
    · exact pass_sound pass313 hf hf.1
    · exact pass_sound pass314 hf hf.1
    · exact pass_sound pass315 hf hf.1
    · exact pass_sound pass320 hf hf.1
    · exact pass_sound pass321 hf hf.1
    · exact pass_sound pass322 hf hf.1
    · exact pass_sound pass323 hf hf.1
    · exact pass_sound pass324 hf hf.1
    · exact pass_sound pass325 hf hf.1
    · exact pass_sound pass330 hf hf.1
    · exact pass_sound pass331 hf hf.1
    · exact pass_sound pass332 hf hf.1
    · exact pass_sound pass333 hf hf.1
    · exact pass_sound pass334 hf hf.1
    · exact pass_sound pass335 hf hf.1
    · exact pass_sound pass340 hf hf.1
    · exact pass_sound pass341 hf hf.1
    · exact pass_sound pass342 hf hf.1
    · exact pass_sound pass343 hf hf.1
    · exact pass_sound pass344 hf hf.1
    · exact pass_sound pass345 hf hf.1
  obtain ⟨z,hz,he⟩ := H
  exact ⟨z,hz,fun i => by rw [← he]; exact hg i⟩

#print axioms tables3
end Project
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
