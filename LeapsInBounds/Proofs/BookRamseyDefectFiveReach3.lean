module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveData3

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit3_w : ∀ y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, ∀ w : Fin 6,
    let v := vec3 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 w
    nzCheck v = true → hasRow raw3 v = true := by decide +kernel

theorem reach3 (n : Hist) (hn : ∀ t, 0 ≤ n t) (h : Constraints low[3] n) :
    hasRow raw3 (hist n) = true := by
  obtain ⟨y,b7,b11,b13,b14,b19,b21,b22,b25,b26,b28,w,hv⟩ := shape3 n hn h
  have hx := hist_nonneg n hn
  rw [hv] at hx ⊢
  exact hit3_w y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 w hx

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five
