module
public import LeapsInBounds.Proofs.BookRamseyDefectPathOrder
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC000LL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC000LRL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC000LRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC000RLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC000RLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC000RR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC001L
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC001RLLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC001RLLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC001RLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC001RRLLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC001RRLLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC001RRLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC001RRRLLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC001RRRLLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC001RRRLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC001RRRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC002A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC003A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011LL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011LR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011RLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011RLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011RRLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011RRLRL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011RRLRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011RRRLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011RRRLRLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011RRRLRLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011RRRLRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011RRRRLL
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011RRRRLR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC011RRRRR
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC012A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC013A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC022A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC023A
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC033A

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
theorem pass000 : pass twelve[0] survivor0Rows (allowed twelve[0] sideA[0] sideA[0]) (.split 0 5636 (.split 1 6672 ac000LL (.split 1 6416 ac000LRL ac000LRR)) (.split 0 5380 (.split 1 4880 ac000RLL ac000RLR) ac000RR)) = true :=
  (show pass twelve[0] survivor0Rows (allowed twelve[0] sideA[0] sideA[0]) (.split 0 5636 (.split 1 6672 ac000LL (.split 1 6416 ac000LRL ac000LRR)) (.split 0 5380 (.split 1 4880 ac000RLL ac000RLR) ac000RR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (allowed twelve[0] sideA[0] sideA[0]) 0 [5636]) (.split 1 6672 ac000LL (.split 1 6416 ac000LRL ac000LRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified000LL,(show pass twelve[0] survivor0Rows (dropRow (put (allowed twelve[0] sideA[0] sideA[0]) 0 [5636]) 1 6672) (.split 1 6416 ac000LRL ac000LRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified000LRL,verified000LRR⟩)⟩),(show pass twelve[0] survivor0Rows (dropRow (allowed twelve[0] sideA[0] sideA[0]) 0 5636) (.split 0 5380 (.split 1 4880 ac000RLL ac000RLR) ac000RR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (dropRow (allowed twelve[0] sideA[0] sideA[0]) 0 5636) 0 [5380]) (.split 1 4880 ac000RLL ac000RLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified000RLL,verified000RLR⟩),verified000RR⟩)⟩)

theorem pass001 : pass twelve[0] survivor0Rows (allowed twelve[0] sideA[0] sideA[1]) (.split 0 4868 ac001L (.split 0 5636 (.split 1 4880 (.split 4 386 ac001RLLL ac001RLLR) ac001RLR) (.split 0 6404 (.split 1 4880 (.split 4 578 ac001RRLLL ac001RRLLR) ac001RRLR) (.split 0 7172 (.split 1 4880 (.split 4 194 ac001RRRLLL ac001RRRLLR) ac001RRRLR) ac001RRRR)))) = true :=
  (show pass twelve[0] survivor0Rows (allowed twelve[0] sideA[0] sideA[1]) (.split 0 4868 ac001L (.split 0 5636 (.split 1 4880 (.split 4 386 ac001RLLL ac001RLLR) ac001RLR) (.split 0 6404 (.split 1 4880 (.split 4 578 ac001RRLLL ac001RRLLR) ac001RRLR) (.split 0 7172 (.split 1 4880 (.split 4 194 ac001RRRLLL ac001RRRLLR) ac001RRRLR) ac001RRRR)))) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified001L,(show pass twelve[0] survivor0Rows (dropRow (allowed twelve[0] sideA[0] sideA[1]) 0 4868) (.split 0 5636 (.split 1 4880 (.split 4 386 ac001RLLL ac001RLLR) ac001RLR) (.split 0 6404 (.split 1 4880 (.split 4 578 ac001RRLLL ac001RRLLR) ac001RRLR) (.split 0 7172 (.split 1 4880 (.split 4 194 ac001RRRLLL ac001RRRLLR) ac001RRRLR) ac001RRRR))) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (dropRow (allowed twelve[0] sideA[0] sideA[1]) 0 4868) 0 [5636]) (.split 1 4880 (.split 4 386 ac001RLLL ac001RLLR) ac001RLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (put (dropRow (allowed twelve[0] sideA[0] sideA[1]) 0 4868) 0 [5636]) 1 [4880]) (.split 4 386 ac001RLLL ac001RLLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified001RLLL,verified001RLLR⟩),verified001RLR⟩),(show pass twelve[0] survivor0Rows (dropRow (dropRow (allowed twelve[0] sideA[0] sideA[1]) 0 4868) 0 5636) (.split 0 6404 (.split 1 4880 (.split 4 578 ac001RRLLL ac001RRLLR) ac001RRLR) (.split 0 7172 (.split 1 4880 (.split 4 194 ac001RRRLLL ac001RRRLLR) ac001RRRLR) ac001RRRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (dropRow (dropRow (allowed twelve[0] sideA[0] sideA[1]) 0 4868) 0 5636) 0 [6404]) (.split 1 4880 (.split 4 578 ac001RRLLL ac001RRLLR) ac001RRLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (put (dropRow (dropRow (allowed twelve[0] sideA[0] sideA[1]) 0 4868) 0 5636) 0 [6404]) 1 [4880]) (.split 4 578 ac001RRLLL ac001RRLLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified001RRLLL,verified001RRLLR⟩),verified001RRLR⟩),(show pass twelve[0] survivor0Rows (dropRow (dropRow (dropRow (allowed twelve[0] sideA[0] sideA[1]) 0 4868) 0 5636) 0 6404) (.split 0 7172 (.split 1 4880 (.split 4 194 ac001RRRLLL ac001RRRLLR) ac001RRRLR) ac001RRRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (dropRow (dropRow (dropRow (allowed twelve[0] sideA[0] sideA[1]) 0 4868) 0 5636) 0 6404) 0 [7172]) (.split 1 4880 (.split 4 194 ac001RRRLLL ac001RRRLLR) ac001RRRLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (put (dropRow (dropRow (dropRow (allowed twelve[0] sideA[0] sideA[1]) 0 4868) 0 5636) 0 6404) 0 [7172]) 1 [4880]) (.split 4 194 ac001RRRLLL ac001RRRLLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified001RRRLLL,verified001RRRLLR⟩),verified001RRRLR⟩),verified001RRRR⟩)⟩)⟩)⟩)

theorem pass002 : pass twelve[0] survivor0Rows (allowed twelve[0] sideA[0] sideA[2]) ac002A = true :=
  verified002A

theorem pass003 : pass twelve[0] survivor0Rows (allowed twelve[0] sideA[0] sideA[3]) ac003A = true :=
  verified003A

theorem pass011 : pass twelve[0] survivor0Rows (allowed twelve[0] sideA[1] sideA[1]) (.split 0 4868 (.split 1 5640 ac011LL ac011LR) (.split 0 5380 (.split 1 5640 ac011RLL ac011RLR) (.split 0 5636 (.split 1 5384 ac011RRLL (.split 1 6408 ac011RRLRL ac011RRLRR)) (.split 0 6404 (.split 1 6664 ac011RRRLL (.split 1 5640 (.split 4 388 ac011RRRLRLL ac011RRRLRLR) ac011RRRLRR)) (.split 0 6660 (.split 1 6408 ac011RRRRLL ac011RRRRLR) ac011RRRRR))))) = true :=
  (show pass twelve[0] survivor0Rows (allowed twelve[0] sideA[1] sideA[1]) (.split 0 4868 (.split 1 5640 ac011LL ac011LR) (.split 0 5380 (.split 1 5640 ac011RLL ac011RLR) (.split 0 5636 (.split 1 5384 ac011RRLL (.split 1 6408 ac011RRLRL ac011RRLRR)) (.split 0 6404 (.split 1 6664 ac011RRRLL (.split 1 5640 (.split 4 388 ac011RRRLRLL ac011RRRLRLR) ac011RRRLRR)) (.split 0 6660 (.split 1 6408 ac011RRRRLL ac011RRRRLR) ac011RRRRR))))) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (allowed twelve[0] sideA[1] sideA[1]) 0 [4868]) (.split 1 5640 ac011LL ac011LR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified011LL,verified011LR⟩),(show pass twelve[0] survivor0Rows (dropRow (allowed twelve[0] sideA[1] sideA[1]) 0 4868) (.split 0 5380 (.split 1 5640 ac011RLL ac011RLR) (.split 0 5636 (.split 1 5384 ac011RRLL (.split 1 6408 ac011RRLRL ac011RRLRR)) (.split 0 6404 (.split 1 6664 ac011RRRLL (.split 1 5640 (.split 4 388 ac011RRRLRLL ac011RRRLRLR) ac011RRRLRR)) (.split 0 6660 (.split 1 6408 ac011RRRRLL ac011RRRRLR) ac011RRRRR)))) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (dropRow (allowed twelve[0] sideA[1] sideA[1]) 0 4868) 0 [5380]) (.split 1 5640 ac011RLL ac011RLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified011RLL,verified011RLR⟩),(show pass twelve[0] survivor0Rows (dropRow (dropRow (allowed twelve[0] sideA[1] sideA[1]) 0 4868) 0 5380) (.split 0 5636 (.split 1 5384 ac011RRLL (.split 1 6408 ac011RRLRL ac011RRLRR)) (.split 0 6404 (.split 1 6664 ac011RRRLL (.split 1 5640 (.split 4 388 ac011RRRLRLL ac011RRRLRLR) ac011RRRLRR)) (.split 0 6660 (.split 1 6408 ac011RRRRLL ac011RRRRLR) ac011RRRRR))) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (dropRow (dropRow (allowed twelve[0] sideA[1] sideA[1]) 0 4868) 0 5380) 0 [5636]) (.split 1 5384 ac011RRLL (.split 1 6408 ac011RRLRL ac011RRLRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified011RRLL,(show pass twelve[0] survivor0Rows (dropRow (put (dropRow (dropRow (allowed twelve[0] sideA[1] sideA[1]) 0 4868) 0 5380) 0 [5636]) 1 5384) (.split 1 6408 ac011RRLRL ac011RRLRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified011RRLRL,verified011RRLRR⟩)⟩),(show pass twelve[0] survivor0Rows (dropRow (dropRow (dropRow (allowed twelve[0] sideA[1] sideA[1]) 0 4868) 0 5380) 0 5636) (.split 0 6404 (.split 1 6664 ac011RRRLL (.split 1 5640 (.split 4 388 ac011RRRLRLL ac011RRRLRLR) ac011RRRLRR)) (.split 0 6660 (.split 1 6408 ac011RRRRLL ac011RRRRLR) ac011RRRRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (dropRow (dropRow (dropRow (allowed twelve[0] sideA[1] sideA[1]) 0 4868) 0 5380) 0 5636) 0 [6404]) (.split 1 6664 ac011RRRLL (.split 1 5640 (.split 4 388 ac011RRRLRLL ac011RRRLRLR) ac011RRRLRR)) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified011RRRLL,(show pass twelve[0] survivor0Rows (dropRow (put (dropRow (dropRow (dropRow (allowed twelve[0] sideA[1] sideA[1]) 0 4868) 0 5380) 0 5636) 0 [6404]) 1 6664) (.split 1 5640 (.split 4 388 ac011RRRLRLL ac011RRRLRLR) ac011RRRLRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (dropRow (put (dropRow (dropRow (dropRow (allowed twelve[0] sideA[1] sideA[1]) 0 4868) 0 5380) 0 5636) 0 [6404]) 1 6664) 1 [5640]) (.split 4 388 ac011RRRLRLL ac011RRRLRLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified011RRRLRLL,verified011RRRLRLR⟩),verified011RRRLRR⟩)⟩),(show pass twelve[0] survivor0Rows (dropRow (dropRow (dropRow (dropRow (allowed twelve[0] sideA[1] sideA[1]) 0 4868) 0 5380) 0 5636) 0 6404) (.split 0 6660 (.split 1 6408 ac011RRRRLL ac011RRRRLR) ac011RRRRR) = true by rw [pass,Bool.and_eq_true]; exact ⟨(show pass twelve[0] survivor0Rows (put (dropRow (dropRow (dropRow (dropRow (allowed twelve[0] sideA[1] sideA[1]) 0 4868) 0 5380) 0 5636) 0 6404) 0 [6660]) (.split 1 6408 ac011RRRRLL ac011RRRRLR) = true by rw [pass,Bool.and_eq_true]; exact ⟨verified011RRRRLL,verified011RRRRLR⟩),verified011RRRRR⟩)⟩)⟩)⟩)⟩)

theorem pass012 : pass twelve[0] survivor0Rows (allowed twelve[0] sideA[1] sideA[2]) ac012A = true :=
  verified012A

theorem pass013 : pass twelve[0] survivor0Rows (allowed twelve[0] sideA[1] sideA[3]) ac013A = true :=
  verified013A

theorem pass022 : pass twelve[0] survivor0Rows (allowed twelve[0] sideA[2] sideA[2]) ac022A = true :=
  verified022A

theorem pass023 : pass twelve[0] survivor0Rows (allowed twelve[0] sideA[2] sideA[3]) ac023A = true :=
  verified023A

theorem pass033 : pass twelve[0] survivor0Rows (allowed twelve[0] sideA[3] sideA[3]) ac033A = true :=
  verified033A

theorem tables0 (hr : Reduced a b twelve[0]) :
    ∃ a' b', Reduced (A := A) a' b' twelve[0] ∧
      ∃ z ∈ survivor0Rows, ∀ i, Represents b' i (z.getD i.val 0) := by
  obtain ⟨a',b',i,j,hi,hj,hij,h',ex,ey⟩ :=
    ordered hr (by decide +kernel) sideA rfl rfl (by decide +kernel) (by decide +kernel)
  refine ⟨a',b',h',?_⟩
  obtain ⟨f,hg,hf⟩ := actual_fit h' ex ey
  change i < 4 at hi
  change j < 4 at hj
  have H : ∃ z ∈ survivor0Rows, ∀ i : J, f i = z.getD i.val 0 := by
    interval_cases i <;> interval_cases j <;> try omega
    · exact pass_sound pass000 hf hf.1
    · exact pass_sound pass001 hf hf.1
    · exact pass_sound pass002 hf hf.1
    · exact pass_sound pass003 hf hf.1
    · exact pass_sound pass011 hf hf.1
    · exact pass_sound pass012 hf hf.1
    · exact pass_sound pass013 hf hf.1
    · exact pass_sound pass022 hf hf.1
    · exact pass_sound pass023 hf hf.1
    · exact pass_sound pass033 hf hf.1
  obtain ⟨z,hz,he⟩ := H
  exact ⟨z,hz,fun i => by rw [← he]; exact hg i⟩

#print axioms tables0

/-- Both locations of the marked empty column project to the same constraints.
The 15-row extension and the final column budgets are still checked separately. -/
private theorem fit_zero {x y : List ℕ} {f : J → ℕ} (h : Fit twelve[1] x y f) :
    Fit twelve[0] x y f := by
  refine ⟨h.1,h.2.1,?_⟩
  intro s hs k m
  have e : ∀ i, mark twelve[0] i = mark twelve[1] i := by decide +kernel
  have hc := h.2.2 s hs k m
  simp only [Cut,bCount,eCount,e] at hc ⊢
  exact hc

theorem tables1 (hr : Reduced a b twelve[1]) :
    ∃ a' b', Reduced (A := A) a' b' twelve[1] ∧
      ∃ z ∈ survivor1Rows, ∀ i, Represents b' i (z.getD i.val 0) := by
  obtain ⟨a',b',i,j,hi,hj,hij,h',ex,ey⟩ :=
    ordered hr (by decide +kernel) sideA rfl rfl (by decide +kernel) (by decide +kernel)
  refine ⟨a',b',h',?_⟩
  obtain ⟨f,hg,h₁⟩ := actual_fit h' ex ey
  have hf := fit_zero h₁
  change i < 4 at hi
  change j < 4 at hj
  have H : ∃ z ∈ survivor1Rows, ∀ i : J, f i = z.getD i.val 0 := by
    interval_cases i <;> interval_cases j <;> try omega
    · exact pass_sound pass000 hf hf.1
    · exact pass_sound pass001 hf hf.1
    · exact pass_sound pass002 hf hf.1
    · exact pass_sound pass003 hf hf.1
    · exact pass_sound pass011 hf hf.1
    · exact pass_sound pass012 hf hf.1
    · exact pass_sound pass013 hf hf.1
    · exact pass_sound pass022 hf hf.1
    · exact pass_sound pass023 hf hf.1
    · exact pass_sound pass033 hf hf.1
  obtain ⟨z,hz,he⟩ := H
  exact ⟨z,hz,fun i => by rw [← he]; exact hg i⟩

#print axioms tables1
end Project
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
