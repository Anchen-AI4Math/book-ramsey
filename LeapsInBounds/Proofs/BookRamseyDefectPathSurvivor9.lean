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

def survivor9Rows : List ℕ := [5634,901,3146,2468,4352,584,4388,5130,602,2339,133,524,209]

private def table9 (i : J) := survivor9Rows.getD i.val 0

private theorem tableB :
    ∀ i : J, bCount twelve[9] i (table9 i) = (![1,1,0,0,1,1,1,1,0,0,1,1,0] : J → ℤ) i := by
  decide +kernel

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

private def four (u v w t : Fin 2) : J → ℤ :=
  ![u.val,1-(u.val:ℤ),0,0,v.val,1-(v.val:ℤ),w.val,1-(w.val:ℤ),0,0,t.val,1-(t.val:ℤ),0]

private def cert (u v w t : Fin 2) : List V :=
  let cuts : List (List V) :=
    [[14,20,7],
     [14,20,7],
     [9,14,8],
     [13,21,7],
     [19,8],
     [14,15,7],
     [19,8],
     [13,21,7],
     [10,19,7],
     [19,7],
     [13,16,7],
     [19,7],
     [11,14,7],
     [9,14,7],
     [14,20,8],
     [9,13,7]]
  cuts.getD (u.val+2*v.val+4*w.val+8*t.val) []

private theorem middle : ∀ u v w t : Fin 2,
    let s := cert u v w t
    s.Nodup ∧ (∀ i ∈ s, i ∈ outside) ∧
      passes15 twelve[9] (extend twelve[9] table9 (four u v w t) 0) s = false := by
  decide +kernel

private theorem small {z : ℤ} (h : 0 ≤ z ∧ z ≤ 1) : ∃ i : Fin 2, z = (i.val:ℤ) := by
  exact ⟨⟨z.toNat,by omega⟩,by simp; omega⟩

theorem survivor9 (hr : Reduced a b twelve[9])
    (hf : ∀ i, Represents b i (survivor9Rows.getD i.val 0)) : False := by
  change ∀ i, Represents b i (table9 i) at hf
  let g := firstB b
  let q := fun i => row b (off i) 8
  obtain ⟨bg,bq,left,right,cen,cen'⟩ := column_laws hr (by decide +kernel)
  change ∀ i, 0 ≤ g i ∧ g i ≤ 1 at bg
  change ∀ i, 0 ≤ q i ∧ q i ≤ 1 at bq
  change g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 12 = 2 at left
  change g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 = 2 at right
  change row b 7 8 + g 4 + g 5 + g 10 + g 11 = 2 at cen
  change row b 7 8 + q 4 + q 5 + q 10 + q 11 = 2 at cen'
  have massB (i) : g i + q i = (![1,1,0,0,1,1,1,1,0,0,1,1,0] : J → ℤ) i :=
    (both hr hf i).trans (tableB i)
  have w2 : g 2 + q 2 = 0 := massB 2
  have w3 : g 3 + q 3 = 0 := massB 3
  have w4 : g 4 + q 4 = 1 := massB 4
  have w5 : g 5 + q 5 = 1 := massB 5
  have w8 : g 8 + q 8 = 0 := massB 8
  have w9 : g 9 + q 9 = 0 := massB 9
  have w10 : g 10 + q 10 = 1 := massB 10
  have w11 : g 11 + q 11 = 1 := massB 11
  have w12 : g 12 + q 12 = 0 := massB 12
  have f2 : g 2 = 0 := by have := bg 2; have := bq 2; omega
  have f3 : g 3 = 0 := by have := bg 3; have := bq 3; omega
  have f8 : g 8 = 0 := by have := bg 8; have := bq 8; omega
  have f9 : g 9 = 0 := by have := bg 9; have := bq 9; omega
  have f12 : g 12 = 0 := by have := bg 12; have := bq 12; omega
  have b0 := bg 0
  have b1 := bg 1
  have b4 := bg 4
  have b5 := bg 5
  have b6 := bg 6
  have b7 := bg 7
  have b10 := bg 10
  have b11 := bg 11
  have hb : row b 7 8 = 0 := by omega
  have H := extend_eq hr hf
  rw [hb] at H
  have splits : g 4 + g 5 = 0 ∨ g 4 + g 5 = 1 ∨ g 4 + g 5 = 2 := by omega
  rcases splits with hs|hs|hs
  · have he : firstB b = ![1,1,0,0,0,0,0,0,0,0,1,1,0] := by
      change g = _
      funext i
      have a0 : g 0 = 1 := by omega
      have a1 : g 1 = 1 := by omega
      have a4 : g 4 = 0 := by omega
      have a5 : g 5 = 0 := by omega
      have a6 : g 6 = 0 := by omega
      have a7 : g 7 = 0 := by omega
      have a10 : g 10 = 1 := by omega
      have a11 : g 11 = 1 := by omega
      fin_cases i <;> assumption
    rw [he] at H
    have C := cut15 hr H [9,10] (by decide +kernel) (by decide +kernel)
    revert C
    decide +kernel
  · obtain ⟨u,hu⟩ := small b0
    obtain ⟨v,hv⟩ := small b4
    obtain ⟨w,hw⟩ := small b6
    obtain ⟨t,ht⟩ := small b10
    have he : firstB b = four u v w t := by
      change g = _
      funext i
      have a0 : g 0 = (u.val:ℤ) := by omega
      have a1 : g 1 = 1-(u.val:ℤ) := by omega
      have a4 : g 4 = (v.val:ℤ) := by omega
      have a5 : g 5 = 1-(v.val:ℤ) := by omega
      have a6 : g 6 = (w.val:ℤ) := by omega
      have a7 : g 7 = 1-(w.val:ℤ) := by omega
      have a10 : g 10 = (t.val:ℤ) := by omega
      have a11 : g 11 = 1-(t.val:ℤ) := by omega
      fin_cases i <;> assumption
    rw [he] at H
    obtain ⟨hn,hm,hbad⟩ := middle u v w t
    exact Bool.false_ne_true (hbad.symm.trans (cut15 hr H _ hn hm))
  · have he : firstB b = ![0,0,0,0,1,1,1,1,0,0,0,0,0] := by
      change g = _
      funext i
      have a0 : g 0 = 0 := by omega
      have a1 : g 1 = 0 := by omega
      have a4 : g 4 = 1 := by omega
      have a5 : g 5 = 1 := by omega
      have a6 : g 6 = 1 := by omega
      have a7 : g 7 = 1 := by omega
      have a10 : g 10 = 0 := by omega
      have a11 : g 11 = 0 := by omega
      fin_cases i <;> assumption
    rw [he] at H
    have C := cut15 hr H [9,10] (by decide +kernel) (by decide +kernel)
    revert C
    decide +kernel

#print axioms survivor9
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
