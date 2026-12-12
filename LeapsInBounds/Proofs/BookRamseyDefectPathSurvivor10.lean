module
public import LeapsInBounds.Proofs.BookRamseyDefectPathFifteen

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

local instance : NeZero p.n := ⟨by decide⟩

def survivor : List ℕ := [5634,2437,1610,2276,4352,776,4364,5130,626,2341,133,522,209]

private def table10 (i : J) := survivor.getD i.val 0

private theorem tableB :
    ∀ i : J, bCount twelve[10] i (table10 i) = (![1,1,1,0,0,1,2,1,0,0,0,1,0] : J → ℤ) i := by
  decide +kernel

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

private theorem choices10 (g : J → ℤ) (h : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hs : g 0 + g 1 + g 2 + g 5 = 2) :
    (g 0 = 1 ∧ g 1 = 1 ∧ g 2 = 0 ∧ g 5 = 0) ∨
      (g 0 = 1 ∧ g 1 = 0 ∧ g 2 = 1 ∧ g 5 = 0) ∨
      (g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 1 ∧ g 5 = 0) ∨
      (g 0 = 1 ∧ g 1 = 0 ∧ g 2 = 0 ∧ g 5 = 1) ∨
      (g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 0 ∧ g 5 = 1) ∨
      (g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 1 ∧ g 5 = 1) := by
  have := h 0
  have := h 1
  have := h 2
  have := h 5
  omega

theorem survivor10 (hr : Reduced a b twelve[10])
    (hf : ∀ i, Represents b i (survivor.getD i.val 0)) : False := by
  change ∀ i, Represents b i (table10 i) at hf
  let g := firstB b
  let q := fun i => row b (off i) 8
  obtain ⟨bg,bq,left,right,cen,cen'⟩ := column_laws hr (by decide +kernel)
  change ∀ i, 0 ≤ g i ∧ g i ≤ 1 at bg
  change ∀ i, 0 ≤ q i ∧ q i ≤ 1 at bq
  change g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 12 = 2 at left
  change g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 = 2 at right
  change row b 7 8 + g 4 + g 5 + g 10 + g 11 = 2 at cen
  change row b 7 8 + q 4 + q 5 + q 10 + q 11 = 2 at cen'
  have massB (i) : g i + q i = (![1,1,1,0,0,1,2,1,0,0,0,1,0] : J → ℤ) i :=
    (both hr hf i).trans (tableB i)
  have w3 : g 3 + q 3 = 0 := massB 3
  have w4 : g 4 + q 4 = 0 := massB 4
  have w5 : g 5 + q 5 = 1 := massB 5
  have w6 : g 6 + q 6 = 2 := massB 6
  have w8 : g 8 + q 8 = 0 := massB 8
  have w9 : g 9 + q 9 = 0 := massB 9
  have w10 : g 10 + q 10 = 0 := massB 10
  have w11 : g 11 + q 11 = 1 := massB 11
  have w12 : g 12 + q 12 = 0 := massB 12
  have f3 : g 3 = 0 := by have := bg 3; have := bq 3; omega
  have f4 : g 4 = 0 := by have := bg 4; have := bq 4; omega
  have f6 : g 6 = 1 := by have := bg 6; have := bq 6; omega
  have f8 : g 8 = 0 := by have := bg 8; have := bq 8; omega
  have f9 : g 9 = 0 := by have := bg 9; have := bq 9; omega
  have f10 : g 10 = 0 := by have := bg 10; have := bq 10; omega
  have f12 : g 12 = 0 := by have := bg 12; have := bq 12; omega
  have hb : row b 7 8 = 1 := by omega
  have f7 : g 7 = g 5 := by omega
  have f11 : g 11 = 1 - g 5 := by omega
  have hs : g 0 + g 1 + g 2 + g 5 = 2 := by omega
  have he : firstB b = ![g 0,g 1,g 2,0,0,g 5,1,g 5,0,0,0,1-g 5,0] := by
    change g = _
    funext i
    fin_cases i <;> first | rfl | assumption
  have H := extend_eq hr hf
  rw [hb,he] at H
  rcases choices10 g bg hs with
    ⟨h0,h1,h2,h5⟩ | ⟨h0,h1,h2,h5⟩ | ⟨h0,h1,h2,h5⟩ | ⟨h0,h1,h2,h5⟩ | ⟨h0,h1,h2,h5⟩ | ⟨h0,h1,h2,h5⟩
  · rw [h0,h1,h2,h5] at H
    have C := cut15 hr H [9,10,20,7] (by decide +kernel) (by decide +kernel)
    revert C
    decide +kernel
  · rw [h0,h1,h2,h5] at H
    have C := cut15 hr H [9,11] (by decide +kernel) (by decide +kernel)
    revert C
    decide +kernel
  · rw [h0,h1,h2,h5] at H
    have C := cut15 hr H [11,20,7] (by decide +kernel) (by decide +kernel)
    revert C
    decide +kernel
  · rw [h0,h1,h2,h5] at H
    have C := cut15 hr H [11,20,8] (by decide +kernel) (by decide +kernel)
    revert C
    decide +kernel
  · rw [h0,h1,h2,h5] at H
    have C := cut15 hr H [9,11] (by decide +kernel) (by decide +kernel)
    revert C
    decide +kernel
  · rw [h0,h1,h2,h5] at H
    have C := cut15 hr H [11,12,14,7] (by decide +kernel) (by decide +kernel)
    revert C
    decide +kernel

#print axioms survivor10
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
