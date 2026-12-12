module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveData1

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit1_0 : ∀ b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, 
    let v := vec1 b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 0
    nzCheck v = true → hasRow raw1 v = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit1_1 : ∀ b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, 
    let v := vec1 b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 1
    nzCheck v = true → hasRow raw1 v = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit1_2 : ∀ b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, 
    let v := vec1 b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 2
    nzCheck v = true → hasRow raw1 v = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit1_3 : ∀ b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, 
    let v := vec1 b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 3
    nzCheck v = true → hasRow raw1 v = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit1_4 : ∀ b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, 
    let v := vec1 b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 4
    nzCheck v = true → hasRow raw1 v = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit1_5 : ∀ b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, 
    let v := vec1 b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 5
    nzCheck v = true → hasRow raw1 v = true := by decide +kernel

theorem reach1 (n : Hist) (hn : ∀ t, 0 ≤ n t) (h : Constraints low[1] n) :
    hasRow raw1 (hist n) = true := by
  obtain ⟨b7,b11,b13,b14,b19,b21,b22,b25,b26,b28,w,hv⟩ := shape1 n hn h
  have hx := hist_nonneg n hn
  rw [hv] at hx ⊢
  fin_cases w
  · exact hit1_0 b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 hx
  · exact hit1_1 b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 hx
  · exact hit1_2 b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 hx
  · exact hit1_3 b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 hx
  · exact hit1_4 b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 hx
  · exact hit1_5 b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 hx

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five
