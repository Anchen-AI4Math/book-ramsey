module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveData2

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit2_0 : ∀ y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, 
    let v := vec2 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 0
    nzCheck v = true → hasRow raw2 v = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit2_1 : ∀ y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, 
    let v := vec2 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 1
    nzCheck v = true → hasRow raw2 v = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit2_2 : ∀ y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, 
    let v := vec2 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 2
    nzCheck v = true → hasRow raw2 v = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit2_3 : ∀ y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, 
    let v := vec2 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 3
    nzCheck v = true → hasRow raw2 v = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit2_4 : ∀ y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, 
    let v := vec2 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 4
    nzCheck v = true → hasRow raw2 v = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit2_5 : ∀ y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, 
    let v := vec2 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 5
    nzCheck v = true → hasRow raw2 v = true := by decide +kernel

theorem reach2 (n : Hist) (hn : ∀ t, 0 ≤ n t) (h : Constraints low[2] n) :
    hasRow raw2 (hist n) = true := by
  obtain ⟨y,b7,b11,b13,b14,b19,b21,b22,b25,b26,b28,w,hv⟩ := shape2 n hn h
  have hx := hist_nonneg n hn
  rw [hv] at hx ⊢
  fin_cases w
  · exact hit2_0 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 hx
  · exact hit2_1 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 hx
  · exact hit2_2 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 hx
  · exact hit2_3 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 hx
  · exact hit2_4 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 hx
  · exact hit2_5 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 hx

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five
