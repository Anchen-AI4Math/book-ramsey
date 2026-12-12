module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveCheck0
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

theorem part1_0 : ((raw1.drop 0).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_1 : ((raw1.drop 6).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_2 : ((raw1.drop 12).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_3 : ((raw1.drop 18).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_4 : ((raw1.drop 24).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_5 : ((raw1.drop 30).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_6 : ((raw1.drop 36).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_7 : ((raw1.drop 42).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

