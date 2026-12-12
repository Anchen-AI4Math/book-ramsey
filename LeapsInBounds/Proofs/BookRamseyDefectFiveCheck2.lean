module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveCheck1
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

theorem part1_8 : ((raw1.drop 48).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_9 : ((raw1.drop 54).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_10 : ((raw1.drop 60).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_11 : ((raw1.drop 66).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_12 : ((raw1.drop 72).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_13 : ((raw1.drop 78).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_14 : ((raw1.drop 84).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_15 : ((raw1.drop 90).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel
theorem part1_16 : ((raw1.drop 96).take 6).all (fun x => decide (Raw.valid low[1] x)) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

