module
public import LeapsInBounds.Proofs.BookRamseyDefectPathFinish
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04
public import LeapsInBounds.Proofs.BookRamseyDefectPathFull04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 50000000
set_option maxRecDepth 16384

local instance : NeZero p.n := ⟨by decide⟩

private def w0 : List Finish :=
  [.cut [9,11,20,8],
    .cut [11,8],
    .cut [11,18],
    .cut [11,18],
    .cut [11,18],
    .cut [18,20],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [18,20],
    .cut [11,18],
    .cut [11,18],
    .cut [11,18],
    .cut [11,7],
    .cut [9,11,20,7]]

theorem replay0_0 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 0 []).getD j.val 0) c = true :=
  ⟨w0,by decide +kernel⟩

theorem replay1_0 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 0 []).getD j.val 0) c = true :=
  ⟨w0,by decide +kernel⟩

private def w1 : List Finish :=
  [.cut [13,14,15],
    .cut [12,14],
    .cut [12,14],
    .cut [12,14],
    .cut [12,14],
    .cut [18,20],
    .full 0 true,
    .cut [13,15,17],
    .cut [18,20],
    .cut [18,20],
    .cut [13,15,17],
    .full 0 false,
    .cut [18,20],
    .cut [12,14],
    .cut [12,14],
    .cut [12,14],
    .cut [12,14],
    .cut [13,14,15]]

theorem replay0_1 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 1 []).getD j.val 0) c = true :=
  ⟨w1,by decide +kernel⟩

theorem replay1_1 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 1 []).getD j.val 0) c = true :=
  ⟨w1,by decide +kernel⟩

private def w2 : List Finish :=
  [.cut [12,17],
    .cut [12,17],
    .cut [9,11,20,8],
    .cut [11,8],
    .cut [15,7],
    .cut [12,17],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [12,17],
    .cut [11,7],
    .cut [11,7],
    .cut [9,11,20,7],
    .cut [12,17],
    .cut [12,17]]

theorem replay0_2 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 2 []).getD j.val 0) c = true :=
  ⟨w2,by decide +kernel⟩

theorem replay1_2 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 2 []).getD j.val 0) c = true :=
  ⟨w2,by decide +kernel⟩

private def w3 : List Finish :=
  [.cut [11,7],
    .cut [15,17],
    .cut [11,7],
    .cut [11,7],
    .cut [15,17],
    .cut [11,7]]

theorem replay0_3 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 3 []).getD j.val 0) c = true :=
  ⟨w3,by decide +kernel⟩

theorem replay1_3 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 3 []).getD j.val 0) c = true :=
  ⟨w3,by decide +kernel⟩

private def w4 : List Finish :=
  []

theorem replay0_4 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 4 []).getD j.val 0) c = true :=
  ⟨w4,by decide +kernel⟩

theorem replay1_4 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 4 []).getD j.val 0) c = true :=
  ⟨w4,by decide +kernel⟩

private def w5 : List Finish :=
  [.cut [17,7],
    .cut [9,11],
    .cut [17,7],
    .cut [17,7],
    .cut [9,11],
    .cut [17,7]]

theorem replay0_5 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 5 []).getD j.val 0) c = true :=
  ⟨w5,by decide +kernel⟩

theorem replay1_5 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 5 []).getD j.val 0) c = true :=
  ⟨w5,by decide +kernel⟩

private def w6 : List Finish :=
  [.cut [11,18],
    .cut [11,18],
    .cut [14,15,17,7],
    .cut [17,18],
    .cut [17,7],
    .cut [11,18],
    .cut [11,18],
    .cut [17,8],
    .cut [17,18],
    .cut [17,18],
    .cut [17,7],
    .cut [11,18],
    .cut [11,18],
    .cut [9,7],
    .cut [17,18],
    .cut [14,15,17,8],
    .cut [11,18],
    .cut [11,18]]

theorem replay0_6 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 6 []).getD j.val 0) c = true :=
  ⟨w6,by decide +kernel⟩

theorem replay1_6 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 6 []).getD j.val 0) c = true :=
  ⟨w6,by decide +kernel⟩

private def w7 : List Finish :=
  []

theorem replay0_7 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 7 []).getD j.val 0) c = true :=
  ⟨w7,by decide +kernel⟩

theorem replay1_7 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 7 []).getD j.val 0) c = true :=
  ⟨w7,by decide +kernel⟩

private def w8 : List Finish :=
  [.cut [12,14],
    .cut [12,14],
    .cut [12,14],
    .cut [17,18],
    .cut [12,17],
    .cut [17,7],
    .cut [12,14,17,8],
    .cut [12,17],
    .cut [17,18],
    .cut [17,18],
    .cut [12,17],
    .cut [12,14,17,7],
    .cut [17,8],
    .cut [12,17],
    .cut [17,18],
    .cut [12,14],
    .cut [12,14],
    .cut [12,14]]

theorem replay0_8 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 8 []).getD j.val 0) c = true :=
  ⟨w8,by decide +kernel⟩

theorem replay1_8 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 8 []).getD j.val 0) c = true :=
  ⟨w8,by decide +kernel⟩

private def w9 : List Finish :=
  []

theorem replay0_9 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 9 []).getD j.val 0) c = true :=
  ⟨w9,by decide +kernel⟩

theorem replay1_9 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 9 []).getD j.val 0) c = true :=
  ⟨w9,by decide +kernel⟩

private def w10 : List Finish :=
  [.cut [14,16,20],
    .cut [11,17,8],
    .cut [11,14,7],
    .cut [11,14,7],
    .cut [13,16,7],
    .cut [10,13,7],
    .cut [11,17,7],
    .cut [14,16,20]]

theorem replay0_10 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 10 []).getD j.val 0) c = true :=
  ⟨w10,by decide +kernel⟩

theorem replay1_10 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 10 []).getD j.val 0) c = true :=
  ⟨w10,by decide +kernel⟩

private def w11 : List Finish :=
  [.cut [11,14,7],
    .cut [11,14,7],
    .cut [11,18,8],
    .cut [14,15,19],
    .cut [14,15,19],
    .cut [11,18,7],
    .cut [10,13,7],
    .cut [13,15,7]]

theorem replay0_11 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 11 []).getD j.val 0) c = true :=
  ⟨w11,by decide +kernel⟩

theorem replay1_11 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 11 []).getD j.val 0) c = true :=
  ⟨w11,by decide +kernel⟩

private def w12 : List Finish :=
  [.cut [9,11,19],
    .cut [9,11,19],
    .full 3 true,
    .cut [9,11,19],
    .cut [14,15,7],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [13,16,7],
    .cut [9,11,19],
    .full 3 false,
    .cut [9,11,19],
    .cut [9,11,19]]

theorem replay0_12 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 12 []).getD j.val 0) c = true :=
  ⟨w12,by decide +kernel⟩

theorem replay1_12 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 12 []).getD j.val 0) c = true :=
  ⟨w12,by decide +kernel⟩

private def w13 : List Finish :=
  [.cut [16,7],
    .cut [9,10,16],
    .cut [11,14,7],
    .cut [9,11],
    .cut [9,11],
    .cut [9,11],
    .cut [9,15,16],
    .cut [11,19,7],
    .cut [11,19,7],
    .cut [9,16,7],
    .cut [11,19,8],
    .cut [9,15,16],
    .cut [9,11],
    .cut [9,11],
    .cut [9,11],
    .cut [9,10,7],
    .cut [9,10,16],
    .cut [16,8]]

theorem replay0_13 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 13 []).getD j.val 0) c = true :=
  ⟨w13,by decide +kernel⟩

theorem replay1_13 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 13 []).getD j.val 0) c = true :=
  ⟨w13,by decide +kernel⟩

private def w14 : List Finish :=
  [.cut [13,7],
    .cut [10,14,16],
    .cut [10,14,16],
    .cut [9,11,19],
    .cut [14,17,7],
    .cut [13,7],
    .cut [13,7],
    .cut [13,7],
    .cut [13,7],
    .cut [13,8],
    .cut [13,8],
    .cut [13,8],
    .cut [13,8],
    .cut [13,16,7],
    .cut [9,11,19],
    .cut [10,14,16],
    .cut [10,14,16],
    .cut [13,8]]

theorem replay0_14 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 14 []).getD j.val 0) c = true :=
  ⟨w14,by decide +kernel⟩

theorem replay1_14 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 14 []).getD j.val 0) c = true :=
  ⟨w14,by decide +kernel⟩

private def w15 : List Finish :=
  [.cut [9,11],
    .cut [9,15,19],
    .cut [11,14,7],
    .cut [9,16,19],
    .cut [11,14,7],
    .cut [9,15,19],
    .cut [11,19,7],
    .cut [9,16,19],
    .cut [11,13,7],
    .cut [12,14,7],
    .cut [9,16,19],
    .cut [11,19,8],
    .cut [9,15,19],
    .cut [13,20,7],
    .cut [9,16,19],
    .cut [10,13,7],
    .cut [9,15,19],
    .cut [9,11]]

theorem replay0_15 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 15 []).getD j.val 0) c = true :=
  ⟨w15,by decide +kernel⟩

theorem replay1_15 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 15 []).getD j.val 0) c = true :=
  ⟨w15,by decide +kernel⟩

private def w16 : List Finish :=
  [.cut [13,14,7],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [14,15,19],
    .full 5 true,
    .cut [9,12,16],
    .cut [9,12,16],
    .cut [9,12,16],
    .cut [9,12,16],
    .full 5 false,
    .cut [14,15,19],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [9,11,7]]

theorem replay0_16 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 16 []).getD j.val 0) c = true :=
  ⟨w16,by decide +kernel⟩

theorem replay1_16 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 16 []).getD j.val 0) c = true :=
  ⟨w16,by decide +kernel⟩

private def w17 : List Finish :=
  [.cut [12,17,7],
    .cut [10,14,15],
    .full 1 true,
    .full 1 false,
    .cut [10,14,15],
    .cut [12,17,8]]

theorem replay0_17 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 17 []).getD j.val 0) c = true :=
  ⟨w17,by decide +kernel⟩

theorem replay1_17 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 17 []).getD j.val 0) c = true :=
  ⟨w17,by decide +kernel⟩

private def w18 : List Finish :=
  [.cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [14,16,7],
    .cut [9,12,16],
    .cut [11,18],
    .cut [11,18],
    .full 2 true,
    .cut [9,12,16],
    .cut [9,12,16],
    .full 2 false,
    .cut [11,18],
    .cut [11,18],
    .cut [9,12,16],
    .cut [9,12,7],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14]]

theorem replay0_18 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 18 []).getD j.val 0) c = true :=
  ⟨w18,by decide +kernel⟩

theorem replay1_18 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 18 []).getD j.val 0) c = true :=
  ⟨w18,by decide +kernel⟩

private def w19 : List Finish :=
  []

theorem replay0_19 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 19 []).getD j.val 0) c = true :=
  ⟨w19,by decide +kernel⟩

theorem replay1_19 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 19 []).getD j.val 0) c = true :=
  ⟨w19,by decide +kernel⟩

private def w20 : List Finish :=
  [.cut [12,17],
    .cut [12,17],
    .cut [11,8],
    .full 4 true,
    .cut [15,17],
    .cut [12,17],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [12,17],
    .cut [15,17],
    .full 4 false,
    .cut [11,7],
    .cut [12,17],
    .cut [12,17]]

theorem replay0_20 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 20 []).getD j.val 0) c = true :=
  ⟨w20,by decide +kernel⟩

theorem replay1_20 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 20 []).getD j.val 0) c = true :=
  ⟨w20,by decide +kernel⟩

private def w21 : List Finish :=
  [.cut [9,11,20],
    .cut [14,16,7],
    .cut [9,11,20],
    .full 8 true,
    .cut [14,15,19],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [14,15,19],
    .full 8 false,
    .cut [9,11,20],
    .cut [13,15,7],
    .cut [9,11,20]]

theorem replay0_21 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 21 []).getD j.val 0) c = true :=
  ⟨w21,by decide +kernel⟩

theorem replay1_21 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 21 []).getD j.val 0) c = true :=
  ⟨w21,by decide +kernel⟩

private def w22 : List Finish :=
  [.cut [9,10,15],
    .cut [15,7],
    .cut [11,14,7],
    .cut [9,11],
    .cut [9,11],
    .cut [9,11],
    .cut [9,15,16],
    .cut [11,20,7],
    .cut [11,20,7],
    .cut [11,20,8],
    .cut [9,15,7],
    .cut [9,15,16],
    .cut [9,11],
    .cut [9,11],
    .cut [9,11],
    .cut [9,10,7],
    .cut [15,8],
    .cut [9,10,15]]

theorem replay0_22 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 22 []).getD j.val 0) c = true :=
  ⟨w22,by decide +kernel⟩

theorem replay1_22 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 22 []).getD j.val 0) c = true :=
  ⟨w22,by decide +kernel⟩

private def w23 : List Finish :=
  [.cut [13,7],
    .cut [14,18,7],
    .cut [12,14,19],
    .cut [10,14,15],
    .cut [10,14,15],
    .cut [13,7],
    .cut [13,7],
    .cut [13,7],
    .cut [13,7],
    .cut [13,8],
    .cut [13,8],
    .cut [13,8],
    .cut [13,8],
    .cut [10,14,15],
    .cut [10,14,15],
    .cut [12,14,19],
    .cut [13,15,7],
    .cut [13,8]]

theorem replay0_23 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 23 []).getD j.val 0) c = true :=
  ⟨w23,by decide +kernel⟩

theorem replay1_23 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 23 []).getD j.val 0) c = true :=
  ⟨w23,by decide +kernel⟩

private def w24 : List Finish :=
  [.cut [9,11],
    .cut [11,14,7],
    .cut [9,15,20],
    .cut [11,14,7],
    .cut [9,16,20],
    .cut [11,13,7],
    .cut [9,15,20],
    .cut [11,20,7],
    .cut [9,16,20],
    .cut [9,16,20],
    .cut [11,20,8],
    .cut [9,15,20],
    .cut [12,14,7],
    .cut [9,16,20],
    .cut [10,13,7],
    .cut [9,15,20],
    .cut [13,19,7],
    .cut [9,11]]

theorem replay0_24 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 24 []).getD j.val 0) c = true :=
  ⟨w24,by decide +kernel⟩

theorem replay1_24 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 24 []).getD j.val 0) c = true :=
  ⟨w24,by decide +kernel⟩

private def w25 : List Finish :=
  [.cut [13,14,7],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [9,12,15],
    .cut [9,12,15],
    .full 10 true,
    .cut [14,16,20],
    .cut [14,16,20],
    .full 10 false,
    .cut [9,12,15],
    .cut [9,12,15],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [9,11,7]]

theorem replay0_25 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 25 []).getD j.val 0) c = true :=
  ⟨w25,by decide +kernel⟩

theorem replay1_25 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 25 []).getD j.val 0) c = true :=
  ⟨w25,by decide +kernel⟩

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
