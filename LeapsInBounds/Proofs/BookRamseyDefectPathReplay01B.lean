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

private def w26 : List Finish :=
  [.cut [12,18,7],
    .cut [10,14,16],
    .full 6 true,
    .full 6 false,
    .cut [10,14,16],
    .cut [12,18,8]]

theorem replay0_26 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 26 []).getD j.val 0) c = true :=
  ⟨w26,by decide +kernel⟩

theorem replay1_26 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 26 []).getD j.val 0) c = true :=
  ⟨w26,by decide +kernel⟩

private def w27 : List Finish :=
  [.cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [9,12,15],
    .cut [14,15,7],
    .cut [11,17],
    .cut [11,17],
    .cut [9,12,15],
    .full 7 true,
    .full 7 false,
    .cut [9,12,15],
    .cut [11,17],
    .cut [11,17],
    .cut [9,12,7],
    .cut [9,12,15],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14]]

theorem replay0_27 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 27 []).getD j.val 0) c = true :=
  ⟨w27,by decide +kernel⟩

theorem replay1_27 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 27 []).getD j.val 0) c = true :=
  ⟨w27,by decide +kernel⟩

private def w28 : List Finish :=
  []

theorem replay0_28 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 28 []).getD j.val 0) c = true :=
  ⟨w28,by decide +kernel⟩

theorem replay1_28 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 28 []).getD j.val 0) c = true :=
  ⟨w28,by decide +kernel⟩

private def w29 : List Finish :=
  [.cut [12,18],
    .cut [12,18],
    .cut [11,8],
    .cut [16,18],
    .full 9 true,
    .cut [12,18],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [12,18],
    .full 9 false,
    .cut [16,18],
    .cut [11,7],
    .cut [12,18],
    .cut [12,18]]

theorem replay0_29 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 29 []).getD j.val 0) c = true :=
  ⟨w29,by decide +kernel⟩

theorem replay1_29 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 29 []).getD j.val 0) c = true :=
  ⟨w29,by decide +kernel⟩

private def w30 : List Finish :=
  [.cut [12,18],
    .cut [12,18],
    .cut [13,7],
    .cut [16,18],
    .cut [10,12,16],
    .cut [12,18],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [12,18],
    .cut [10,12,16],
    .cut [16,18],
    .cut [13,8],
    .cut [12,18],
    .cut [12,18]]

theorem replay0_30 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 30 []).getD j.val 0) c = true :=
  ⟨w30,by decide +kernel⟩

theorem replay1_30 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 30 []).getD j.val 0) c = true :=
  ⟨w30,by decide +kernel⟩

private def w31 : List Finish :=
  [.cut [12,18],
    .cut [12,18],
    .cut [9,11,19],
    .cut [16,18],
    .cut [10,12,16],
    .cut [12,18],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [12,18],
    .cut [10,12,16],
    .cut [16,18],
    .cut [9,11,19],
    .cut [12,18],
    .cut [12,18]]

theorem replay0_31 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 31 []).getD j.val 0) c = true :=
  ⟨w31,by decide +kernel⟩

theorem replay1_31 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 31 []).getD j.val 0) c = true :=
  ⟨w31,by decide +kernel⟩

private def w32 : List Finish :=
  [.cut [13,7],
    .cut [13,8],
    .cut [13,8],
    .cut [13,8],
    .cut [13,8],
    .cut [13,16,7],
    .cut [9,11,19],
    .cut [10,14,16],
    .cut [10,14,16],
    .cut [10,14,16],
    .cut [10,14,16],
    .cut [9,11,19],
    .cut [14,17,7],
    .cut [13,7],
    .cut [13,7],
    .cut [13,7],
    .cut [13,7],
    .cut [13,8]]

theorem replay0_32 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 32 []).getD j.val 0) c = true :=
  ⟨w32,by decide +kernel⟩

theorem replay1_32 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 32 []).getD j.val 0) c = true :=
  ⟨w32,by decide +kernel⟩

private def w33 : List Finish :=
  [.cut [9,11,19],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [12,13,7],
    .cut [9,11,19],
    .full 11 true,
    .cut [9,11,19],
    .cut [9,11,19],
    .full 11 false,
    .cut [9,11,19],
    .cut [14,15,7],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [9,11,19]]

theorem replay0_33 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 33 []).getD j.val 0) c = true :=
  ⟨w33,by decide +kernel⟩

theorem replay1_33 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 33 []).getD j.val 0) c = true :=
  ⟨w33,by decide +kernel⟩

private def w34 : List Finish :=
  [.cut [13,7],
    .cut [13,8],
    .cut [13,8],
    .cut [13,8],
    .cut [13,8],
    .cut [10,14,15],
    .cut [10,14,15],
    .cut [9,11,20],
    .cut [13,15,7],
    .cut [14,18,7],
    .cut [9,11,20],
    .cut [10,14,15],
    .cut [10,14,15],
    .cut [13,7],
    .cut [13,7],
    .cut [13,7],
    .cut [13,7],
    .cut [13,8]]

theorem replay0_34 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 34 []).getD j.val 0) c = true :=
  ⟨w34,by decide +kernel⟩

theorem replay1_34 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 34 []).getD j.val 0) c = true :=
  ⟨w34,by decide +kernel⟩

private def w35 : List Finish :=
  [.cut [9,11,20],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [14,15,19],
    .full 12 true,
    .cut [9,11,20],
    .cut [12,13,7],
    .cut [14,16,7],
    .cut [9,11,20],
    .full 12 false,
    .cut [14,15,19],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [10,13],
    .cut [9,11,20]]

theorem replay0_35 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 35 []).getD j.val 0) c = true :=
  ⟨w35,by decide +kernel⟩

theorem replay1_35 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 35 []).getD j.val 0) c = true :=
  ⟨w35,by decide +kernel⟩

private def w36 : List Finish :=
  [.cut [16,18],
    .cut [11,7],
    .cut [13,7,8],
    .cut [13,7,8],
    .cut [11,8],
    .cut [16,18]]

theorem replay0_36 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 36 []).getD j.val 0) c = true :=
  ⟨w36,by decide +kernel⟩

theorem replay1_36 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 36 []).getD j.val 0) c = true :=
  ⟨w36,by decide +kernel⟩

private def w37 : List Finish :=
  [.cut [12,17],
    .cut [12,17],
    .cut [9,11,20],
    .cut [10,12,15],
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
    .cut [10,12,15],
    .cut [9,11,20],
    .cut [12,17],
    .cut [12,17]]

theorem replay0_37 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 37 []).getD j.val 0) c = true :=
  ⟨w37,by decide +kernel⟩

theorem replay1_37 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 37 []).getD j.val 0) c = true :=
  ⟨w37,by decide +kernel⟩

private def w38 : List Finish :=
  [.cut [11,7],
    .cut [15,17],
    .cut [13,7,8],
    .cut [13,7,8],
    .cut [15,17],
    .cut [11,8]]

theorem replay0_38 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 38 []).getD j.val 0) c = true :=
  ⟨w38,by decide +kernel⟩

theorem replay1_38 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 38 []).getD j.val 0) c = true :=
  ⟨w38,by decide +kernel⟩

private def w39 : List Finish :=
  [.cut [12,17],
    .cut [12,17],
    .cut [13,7],
    .cut [10,12,15],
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
    .cut [10,12,15],
    .cut [13,8],
    .cut [12,17],
    .cut [12,17]]

theorem replay0_39 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 39 []).getD j.val 0) c = true :=
  ⟨w39,by decide +kernel⟩

theorem replay1_39 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 39 []).getD j.val 0) c = true :=
  ⟨w39,by decide +kernel⟩

private def w40 : List Finish :=
  [.cut [13,14,15],
    .cut [9,13,15],
    .cut [16,19],
    .cut [16,19],
    .cut [10,14,7],
    .full 23 true,
    .cut [16,19],
    .cut [16,19],
    .cut [13,15,17],
    .cut [13,15,17],
    .cut [16,19],
    .cut [16,19],
    .full 23 false,
    .cut [9,13,7],
    .cut [16,19],
    .cut [16,19],
    .cut [9,13,15],
    .cut [13,14,15]]

theorem replay0_40 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 40 []).getD j.val 0) c = true :=
  ⟨w40,by decide +kernel⟩

theorem replay1_40 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 40 []).getD j.val 0) c = true :=
  ⟨w40,by decide +kernel⟩

private def w41 : List Finish :=
  [.cut [9,10,15],
    .cut [15,17],
    .cut [13,15,7],
    .cut [13,17,7],
    .cut [15,17],
    .cut [10,13,15],
    .cut [10,7],
    .cut [15,17],
    .cut [10,12,7],
    .cut [9,13,7],
    .cut [15,17],
    .cut [10,8],
    .cut [10,13,15],
    .cut [15,17],
    .cut [13,17,8],
    .cut [9,10,7],
    .cut [15,17],
    .cut [9,10,15]]

theorem replay0_41 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 41 []).getD j.val 0) c = true :=
  ⟨w41,by decide +kernel⟩

theorem replay1_41 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 41 []).getD j.val 0) c = true :=
  ⟨w41,by decide +kernel⟩

private def w42 : List Finish :=
  [.cut [19,8],
    .cut [9,13,15],
    .cut [19,7],
    .cut [19,8],
    .cut [10,14,7],
    .cut [10,16,20],
    .cut [19,7],
    .cut [19,8],
    .cut [13,15,17],
    .cut [13,15,17],
    .cut [19,7],
    .cut [19,8],
    .cut [10,16,20],
    .cut [11,13,7],
    .cut [19,7],
    .cut [19,8],
    .cut [9,13,15],
    .cut [19,7]]

theorem replay0_42 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 42 []).getD j.val 0) c = true :=
  ⟨w42,by decide +kernel⟩

theorem replay1_42 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 42 []).getD j.val 0) c = true :=
  ⟨w42,by decide +kernel⟩

private def w43 : List Finish :=
  [.cut [15,17],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [12,14,7],
    .cut [12,14,7],
    .cut [10,13,7],
    .cut [10,13,7],
    .cut [10,13,15],
    .cut [10,13,15],
    .cut [10,13,15],
    .cut [10,13,15],
    .cut [10,13,8],
    .cut [12,14,7],
    .cut [9,13,7],
    .cut [9,13,7],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [15,17]]

theorem replay0_43 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 43 []).getD j.val 0) c = true :=
  ⟨w43,by decide +kernel⟩

theorem replay1_43 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 43 []).getD j.val 0) c = true :=
  ⟨w43,by decide +kernel⟩

private def w44 : List Finish :=
  [.cut [12,18],
    .cut [12,18],
    .cut [13,15,17],
    .cut [17,18],
    .cut [10,16,18],
    .cut [12,18],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [12,18],
    .cut [10,16,18],
    .cut [17,18],
    .cut [13,15,17],
    .cut [12,18],
    .cut [12,18]]

theorem replay0_44 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 44 []).getD j.val 0) c = true :=
  ⟨w44,by decide +kernel⟩

theorem replay1_44 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 44 []).getD j.val 0) c = true :=
  ⟨w44,by decide +kernel⟩

private def w45 : List Finish :=
  [.cut [13,14,17],
    .cut [16,19],
    .cut [10,14,7],
    .cut [13,15,17],
    .cut [16,19],
    .cut [16,19],
    .cut [13,15,17],
    .full 24 true,
    .cut [16,19],
    .cut [16,19],
    .full 24 false,
    .cut [13,15,17],
    .cut [16,19],
    .cut [16,19],
    .cut [13,15,17],
    .cut [9,13,7],
    .cut [16,19],
    .cut [13,14,17]]

theorem replay0_45 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 45 []).getD j.val 0) c = true :=
  ⟨w45,by decide +kernel⟩

theorem replay1_45 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 45 []).getD j.val 0) c = true :=
  ⟨w45,by decide +kernel⟩

private def w46 : List Finish :=
  [.cut [12,18],
    .cut [12,18],
    .cut [19,8],
    .cut [17,18],
    .cut [10,16,18],
    .cut [12,18],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [12,18],
    .cut [10,16,18],
    .cut [17,18],
    .cut [19,7],
    .cut [12,18],
    .cut [12,18]]

theorem replay0_46 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 46 []).getD j.val 0) c = true :=
  ⟨w46,by decide +kernel⟩

theorem replay1_46 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 46 []).getD j.val 0) c = true :=
  ⟨w46,by decide +kernel⟩

private def w47 : List Finish :=
  [.cut [19,8],
    .cut [19,8],
    .cut [10,14,7],
    .cut [13,15,17],
    .cut [19,7],
    .cut [19,8],
    .cut [13,15,17],
    .cut [10,16,20],
    .cut [19,7],
    .cut [19,8],
    .cut [10,16,20],
    .cut [13,15,17],
    .cut [19,7],
    .cut [19,8],
    .cut [13,15,17],
    .cut [11,13,7],
    .cut [19,7],
    .cut [19,7]]

theorem replay0_47 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 47 []).getD j.val 0) c = true :=
  ⟨w47,by decide +kernel⟩

theorem replay1_47 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 47 []).getD j.val 0) c = true :=
  ⟨w47,by decide +kernel⟩

private def w48 : List Finish :=
  [.cut [10,14,20],
    .cut [10,14,7],
    .cut [11,17,8],
    .cut [10,19,7],
    .cut [9,20,7],
    .cut [11,17,7],
    .cut [9,13,7],
    .cut [10,14,20]]

theorem replay0_48 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 48 []).getD j.val 0) c = true :=
  ⟨w48,by decide +kernel⟩

theorem replay1_48 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 48 []).getD j.val 0) c = true :=
  ⟨w48,by decide +kernel⟩

private def w49 : List Finish :=
  [.cut [12,18],
    .cut [12,18],
    .cut [17,7],
    .cut [17,18],
    .full 21 true,
    .cut [12,18],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [12,18],
    .full 21 false,
    .cut [17,18],
    .cut [17,8],
    .cut [12,18],
    .cut [12,18]]

theorem replay0_49 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 49 []).getD j.val 0) c = true :=
  ⟨w49,by decide +kernel⟩

theorem replay1_49 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 49 []).getD j.val 0) c = true :=
  ⟨w49,by decide +kernel⟩

private def w50 : List Finish :=
  [.cut [13,14,7],
    .cut [17,20],
    .cut [9,13,15],
    .cut [10,14,20],
    .cut [17,20],
    .cut [17,20],
    .cut [9,15,18],
    .full 22 true,
    .cut [17,20],
    .cut [17,20],
    .full 22 false,
    .cut [9,15,18],
    .cut [17,20],
    .cut [17,20],
    .cut [10,14,20],
    .cut [9,13,15],
    .cut [17,20],
    .cut [10,19,7]]

theorem replay0_50 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 50 []).getD j.val 0) c = true :=
  ⟨w50,by decide +kernel⟩

theorem replay1_50 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 50 []).getD j.val 0) c = true :=
  ⟨w50,by decide +kernel⟩

private def w51 : List Finish :=
  [.cut [13,14,7],
    .cut [17,20],
    .cut [9,13,20],
    .cut [10,14,15],
    .cut [17,20],
    .cut [17,20],
    .full 18 true,
    .cut [10,15,18],
    .cut [17,20],
    .cut [17,20],
    .cut [10,15,18],
    .full 18 false,
    .cut [17,20],
    .cut [17,20],
    .cut [10,14,15],
    .cut [9,13,20],
    .cut [17,20],
    .cut [9,19,7]]

theorem replay0_51 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 51 []).getD j.val 0) c = true :=
  ⟨w51,by decide +kernel⟩

theorem replay1_51 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 51 []).getD j.val 0) c = true :=
  ⟨w51,by decide +kernel⟩

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
