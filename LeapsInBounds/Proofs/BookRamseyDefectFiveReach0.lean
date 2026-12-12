module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveData0

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem hit0_w : ∀ b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, ∀ w : Fin 6,
    let v := vec0 b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 w
    nzCheck v = true → hasRow raw0 v = true := by decide +kernel

theorem reach0 (n : Hist) (hn : ∀ t, 0 ≤ n t) (h : Constraints low[0] n) :
    hasRow raw0 (hist n) = true := by
  obtain ⟨b7,b11,b13,b14,b19,b21,b22,b25,b26,b28,w,hv⟩ := shape0 n hn h
  have hx := hist_nonneg n hn
  rw [hv] at hx ⊢
  exact hit0_w b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 w hx

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five
