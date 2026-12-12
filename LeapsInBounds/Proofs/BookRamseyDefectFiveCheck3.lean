module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveCheck2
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

theorem raw1_checked : raw1.all (fun x => decide (Raw.valid low[1] x)) = true := by
  change (((raw1.drop 0).take 6) ++ ((raw1.drop 6).take 6) ++ ((raw1.drop 12).take 6) ++ ((raw1.drop 18).take 6) ++ ((raw1.drop 24).take 6) ++ ((raw1.drop 30).take 6) ++ ((raw1.drop 36).take 6) ++ ((raw1.drop 42).take 6) ++ ((raw1.drop 48).take 6) ++ ((raw1.drop 54).take 6) ++ ((raw1.drop 60).take 6) ++ ((raw1.drop 66).take 6) ++ ((raw1.drop 72).take 6) ++ ((raw1.drop 78).take 6) ++ ((raw1.drop 84).take 6) ++ ((raw1.drop 90).take 6) ++ ((raw1.drop 96).take 6)).all (fun x => decide (Raw.valid low[1] x)) = true
  simp only [List.all_append,part1_0, part1_1, part1_2, part1_3, part1_4, part1_5, part1_6, part1_7, part1_8, part1_9, part1_10, part1_11, part1_12, part1_13, part1_14, part1_15, part1_16, Bool.and_true]

theorem part2_0 : ((raw2.drop 0).take 6).all (fun x => decide (Raw.valid low[2] x)) = true := by decide +kernel
theorem part2_1 : ((raw2.drop 6).take 6).all (fun x => decide (Raw.valid low[2] x)) = true := by decide +kernel
theorem raw2_checked : raw2.all (fun x => decide (Raw.valid low[2] x)) = true := by
  change (((raw2.drop 0).take 6) ++ ((raw2.drop 6).take 6)).all (fun x => decide (Raw.valid low[2] x)) = true
  simp only [List.all_append,part2_0, part2_1, Bool.and_true]

theorem raw3_checked : raw3.all (fun x => decide (Raw.valid low[3] x)) = true := by
  decide +kernel


end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

