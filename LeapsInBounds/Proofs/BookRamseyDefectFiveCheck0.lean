module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveTransport
public import LeapsInBounds.Proofs.BookRamseyDefectFiveReach0
public import LeapsInBounds.Proofs.BookRamseyDefectFiveReach1
public import LeapsInBounds.Proofs.BookRamseyDefectFiveReach2
public import LeapsInBounds.Proofs.BookRamseyDefectFiveReach3

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem part0_0 : ((raw0.drop 0).take 6).all (fun x => decide (Raw.valid low[0] x)) = true := by decide +kernel
theorem part0_1 : ((raw0.drop 6).take 6).all (fun x => decide (Raw.valid low[0] x)) = true := by decide +kernel
theorem part0_2 : ((raw0.drop 12).take 6).all (fun x => decide (Raw.valid low[0] x)) = true := by decide +kernel
theorem part0_3 : ((raw0.drop 18).take 6).all (fun x => decide (Raw.valid low[0] x)) = true := by decide +kernel
theorem part0_4 : ((raw0.drop 24).take 6).all (fun x => decide (Raw.valid low[0] x)) = true := by decide +kernel
theorem raw0_checked : raw0.all (fun x => decide (Raw.valid low[0] x)) = true := by
  change (((raw0.drop 0).take 6) ++ ((raw0.drop 6).take 6) ++ ((raw0.drop 12).take 6) ++ ((raw0.drop 18).take 6) ++ ((raw0.drop 24).take 6)).all (fun x => decide (Raw.valid low[0] x)) = true
  simp only [List.all_append,part0_0, part0_1, part0_2, part0_3, part0_4, Bool.and_true]


end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

