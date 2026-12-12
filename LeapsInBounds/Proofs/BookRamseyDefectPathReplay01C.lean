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

private def w52 : List Finish :=
  [.full 14 true,
    .cut [9,16,20],
    .cut [11,18,8],
    .cut [11,18,7],
    .cut [9,16,20],
    .full 14 false]

theorem replay0_52 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 52 []).getD j.val 0) c = true :=
  ⟨w52,by decide +kernel⟩

theorem replay1_52 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 52 []).getD j.val 0) c = true :=
  ⟨w52,by decide +kernel⟩

private def w53 : List Finish :=
  [.cut [12,17],
    .cut [12,17],
    .cut [17,20],
    .full 17 true,
    .cut [10,15,18],
    .cut [12,17],
    .cut [12,17],
    .cut [10,12,7],
    .cut [10,15,18],
    .cut [10,15,18],
    .cut [13,15,7],
    .cut [12,17],
    .cut [12,17],
    .cut [10,15,18],
    .full 17 false,
    .cut [17,20],
    .cut [12,17],
    .cut [12,17]]

theorem replay0_53 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 53 []).getD j.val 0) c = true :=
  ⟨w53,by decide +kernel⟩

theorem replay1_53 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 53 []).getD j.val 0) c = true :=
  ⟨w53,by decide +kernel⟩

private def w54 : List Finish :=
  [.cut [13,14,17],
    .cut [16,19],
    .cut [14,15,17],
    .cut [10,14,7],
    .cut [16,19],
    .cut [16,19],
    .full 19 true,
    .cut [14,15,17],
    .cut [16,19],
    .cut [16,19],
    .cut [14,15,17],
    .full 19 false,
    .cut [16,19],
    .cut [16,19],
    .cut [9,13,7],
    .cut [14,15,17],
    .cut [16,19],
    .cut [13,14,17]]

theorem replay0_54 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 54 []).getD j.val 0) c = true :=
  ⟨w54,by decide +kernel⟩

theorem replay1_54 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 54 []).getD j.val 0) c = true :=
  ⟨w54,by decide +kernel⟩

private def w55 : List Finish :=
  [.cut [19,8],
    .cut [19,8],
    .cut [14,15,17],
    .cut [12,14,7],
    .cut [19,7],
    .cut [19,8],
    .cut [9,16,20],
    .cut [14,15,17],
    .cut [19,7],
    .cut [19,8],
    .cut [14,15,17],
    .cut [9,16,20],
    .cut [19,7],
    .cut [19,8],
    .cut [9,13,7],
    .cut [14,15,17],
    .cut [19,7],
    .cut [19,7]]

theorem replay0_55 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 55 []).getD j.val 0) c = true :=
  ⟨w55,by decide +kernel⟩

theorem replay1_55 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 55 []).getD j.val 0) c = true :=
  ⟨w55,by decide +kernel⟩

private def w56 : List Finish :=
  [.cut [19,7,8],
    .cut [17,8],
    .cut [10,12],
    .cut [10,12],
    .cut [17,7],
    .cut [19,7,8]]

theorem replay0_56 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 56 []).getD j.val 0) c = true :=
  ⟨w56,by decide +kernel⟩

theorem replay1_56 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 56 []).getD j.val 0) c = true :=
  ⟨w56,by decide +kernel⟩

private def w57 : List Finish :=
  [.cut [15,17],
    .cut [10,14,7],
    .cut [10,14,7],
    .cut [10,14,15],
    .cut [10,14,15],
    .cut [9,14,15],
    .cut [9,14,15],
    .cut [9,14,8],
    .cut [11,13,7],
    .cut [9,14,7],
    .cut [9,14,7],
    .cut [9,14,15],
    .cut [9,14,15],
    .cut [10,14,15],
    .cut [10,14,15],
    .cut [11,13,7],
    .cut [11,13,7],
    .cut [15,17]]

theorem replay0_57 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 57 []).getD j.val 0) c = true :=
  ⟨w57,by decide +kernel⟩

theorem replay1_57 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 57 []).getD j.val 0) c = true :=
  ⟨w57,by decide +kernel⟩

private def w58 : List Finish :=
  [.cut [10,14,7],
    .cut [9,13,20],
    .cut [10,20,7],
    .cut [12,17,7],
    .cut [12,17,8],
    .cut [9,19,7],
    .cut [9,13,20],
    .cut [9,13,7]]

theorem replay0_58 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 58 []).getD j.val 0) c = true :=
  ⟨w58,by decide +kernel⟩

theorem replay1_58 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 58 []).getD j.val 0) c = true :=
  ⟨w58,by decide +kernel⟩

private def w59 : List Finish :=
  [.cut [19,8],
    .cut [12,14,7],
    .cut [19,7],
    .cut [19,8],
    .cut [10,14,15],
    .cut [14,15,17],
    .cut [19,7],
    .cut [19,8],
    .cut [9,16,20],
    .cut [9,16,20],
    .cut [19,7],
    .cut [19,8],
    .cut [14,15,17],
    .cut [10,14,15],
    .cut [19,7],
    .cut [19,8],
    .cut [9,13,7],
    .cut [19,7]]

theorem replay0_59 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 59 []).getD j.val 0) c = true :=
  ⟨w59,by decide +kernel⟩

theorem replay1_59 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 59 []).getD j.val 0) c = true :=
  ⟨w59,by decide +kernel⟩

private def w60 : List Finish :=
  [.cut [13,14,15],
    .cut [10,14,7],
    .cut [16,19],
    .cut [16,19],
    .cut [10,14,15],
    .cut [14,15,17],
    .cut [16,19],
    .cut [16,19],
    .full 16 true,
    .full 16 false,
    .cut [16,19],
    .cut [16,19],
    .cut [14,15,17],
    .cut [10,14,15],
    .cut [16,19],
    .cut [16,19],
    .cut [9,13,7],
    .cut [13,14,15]]

theorem replay0_60 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 60 []).getD j.val 0) c = true :=
  ⟨w60,by decide +kernel⟩

theorem replay1_60 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 60 []).getD j.val 0) c = true :=
  ⟨w60,by decide +kernel⟩

private def w61 : List Finish :=
  [.full 13 true,
    .cut [10,16,20],
    .cut [12,18,8],
    .cut [12,18,7],
    .cut [10,16,20],
    .full 13 false]

theorem replay0_61 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 61 []).getD j.val 0) c = true :=
  ⟨w61,by decide +kernel⟩

theorem replay1_61 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 61 []).getD j.val 0) c = true :=
  ⟨w61,by decide +kernel⟩

private def w62 : List Finish :=
  []

theorem replay0_62 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 62 []).getD j.val 0) c = true :=
  ⟨w62,by decide +kernel⟩

theorem replay1_62 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 62 []).getD j.val 0) c = true :=
  ⟨w62,by decide +kernel⟩

private def w63 : List Finish :=
  [.cut [11,17],
    .cut [11,17],
    .cut [17,20],
    .cut [9,15,18],
    .cut [14,15,7],
    .cut [11,17],
    .cut [11,17],
    .cut [9,15,18],
    .full 20 true,
    .full 20 false,
    .cut [9,15,18],
    .cut [11,17],
    .cut [11,17],
    .cut [9,11,7],
    .cut [9,15,18],
    .cut [17,20],
    .cut [11,17],
    .cut [11,17]]

theorem replay0_63 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 63 []).getD j.val 0) c = true :=
  ⟨w63,by decide +kernel⟩

theorem replay1_63 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 63 []).getD j.val 0) c = true :=
  ⟨w63,by decide +kernel⟩

private def w64 : List Finish :=
  [.cut [9,10,15],
    .cut [15,17],
    .cut [14,15,7],
    .cut [10,14,7],
    .cut [15,17],
    .cut [9,8],
    .cut [9,14,15],
    .cut [15,17],
    .cut [14,17,8],
    .cut [14,17,7],
    .cut [15,17],
    .cut [9,14,15],
    .cut [9,7],
    .cut [15,17],
    .cut [9,11,7],
    .cut [9,10,7],
    .cut [15,17],
    .cut [9,10,15]]

theorem replay0_64 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 64 []).getD j.val 0) c = true :=
  ⟨w64,by decide +kernel⟩

theorem replay1_64 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 64 []).getD j.val 0) c = true :=
  ⟨w64,by decide +kernel⟩

private def w65 : List Finish :=
  []

theorem replay0_65 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 65 []).getD j.val 0) c = true :=
  ⟨w65,by decide +kernel⟩

theorem replay1_65 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 65 []).getD j.val 0) c = true :=
  ⟨w65,by decide +kernel⟩

private def w66 : List Finish :=
  [.cut [11,18],
    .cut [11,18],
    .cut [17,7],
    .cut [9,11],
    .cut [9,11],
    .cut [9,11],
    .cut [11,18],
    .full 15 true,
    .cut [17,18],
    .cut [17,18],
    .full 15 false,
    .cut [11,18],
    .cut [9,11],
    .cut [9,11],
    .cut [9,11],
    .cut [17,8],
    .cut [11,18],
    .cut [11,18]]

theorem replay0_66 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 66 []).getD j.val 0) c = true :=
  ⟨w66,by decide +kernel⟩

theorem replay1_66 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 66 []).getD j.val 0) c = true :=
  ⟨w66,by decide +kernel⟩

private def w67 : List Finish :=
  [.cut [19,7,8],
    .cut [9,11],
    .cut [17,7],
    .cut [17,8],
    .cut [9,11],
    .cut [19,7,8]]

theorem replay0_67 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 67 []).getD j.val 0) c = true :=
  ⟨w67,by decide +kernel⟩

theorem replay1_67 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 67 []).getD j.val 0) c = true :=
  ⟨w67,by decide +kernel⟩

private def w68 : List Finish :=
  [.cut [11,18],
    .cut [11,18],
    .cut [14,15,17],
    .cut [9,11],
    .cut [9,11],
    .cut [9,11],
    .cut [11,18],
    .cut [9,16,18],
    .cut [17,18],
    .cut [17,18],
    .cut [9,16,18],
    .cut [11,18],
    .cut [9,11],
    .cut [9,11],
    .cut [9,11],
    .cut [14,15,17],
    .cut [11,18],
    .cut [11,18]]

theorem replay0_68 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 68 []).getD j.val 0) c = true :=
  ⟨w68,by decide +kernel⟩

theorem replay1_68 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 68 []).getD j.val 0) c = true :=
  ⟨w68,by decide +kernel⟩

private def w69 : List Finish :=
  [.cut [11,18],
    .cut [11,18],
    .cut [19,8],
    .cut [9,11],
    .cut [9,11],
    .cut [9,11],
    .cut [11,18],
    .cut [9,16,18],
    .cut [17,18],
    .cut [17,18],
    .cut [9,16,18],
    .cut [11,18],
    .cut [9,11],
    .cut [9,11],
    .cut [9,11],
    .cut [19,7],
    .cut [11,18],
    .cut [11,18]]

theorem replay0_69 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 69 []).getD j.val 0) c = true :=
  ⟨w69,by decide +kernel⟩

theorem replay1_69 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 69 []).getD j.val 0) c = true :=
  ⟨w69,by decide +kernel⟩

private def w70 : List Finish :=
  [.cut [12,14,16],
    .cut [14,7,8],
    .cut [14,7],
    .cut [14,8],
    .cut [14,7,8],
    .cut [12,14,16]]

theorem replay0_70 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 70 []).getD j.val 0) c = true :=
  ⟨w70,by decide +kernel⟩

theorem replay1_70 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 70 []).getD j.val 0) c = true :=
  ⟨w70,by decide +kernel⟩

private def w71 : List Finish :=
  [.cut [12,14,16],
    .cut [14,7,8],
    .cut [14,7],
    .cut [14,8],
    .cut [14,7,8],
    .cut [12,14,16]]

theorem replay0_71 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 71 []).getD j.val 0) c = true :=
  ⟨w71,by decide +kernel⟩

theorem replay1_71 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 71 []).getD j.val 0) c = true :=
  ⟨w71,by decide +kernel⟩

private def w72 : List Finish :=
  [.cut [14,7,8],
    .cut [12,14,15],
    .cut [14,7],
    .cut [14,8],
    .cut [12,14,15],
    .cut [14,7,8]]

theorem replay0_72 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 72 []).getD j.val 0) c = true :=
  ⟨w72,by decide +kernel⟩

theorem replay1_72 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 72 []).getD j.val 0) c = true :=
  ⟨w72,by decide +kernel⟩

private def w73 : List Finish :=
  [.cut [14,7,8],
    .cut [12,14,15],
    .cut [14,7],
    .cut [14,8],
    .cut [12,14,15],
    .cut [14,7,8]]

theorem replay0_73 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 73 []).getD j.val 0) c = true :=
  ⟨w73,by decide +kernel⟩

theorem replay1_73 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 73 []).getD j.val 0) c = true :=
  ⟨w73,by decide +kernel⟩

private def w74 : List Finish :=
  [.cut [19,8],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [9,13,19],
    .cut [16,18,20],
    .cut [9,15,19],
    .cut [10,16,7],
    .cut [9,17,19],
    .cut [14,16,20],
    .cut [14,16,20],
    .cut [9,17,19],
    .cut [11,14,7],
    .cut [9,15,19],
    .cut [16,18,20],
    .cut [9,13,19],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [19,7]]

theorem replay0_74 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 74 []).getD j.val 0) c = true :=
  ⟨w74,by decide +kernel⟩

theorem replay1_74 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 74 []).getD j.val 0) c = true :=
  ⟨w74,by decide +kernel⟩

private def w75 : List Finish :=
  [.cut [19,8],
    .cut [9,17,19],
    .cut [19,7,8],
    .cut [19,7,8],
    .cut [9,17,19],
    .cut [19,7]]

theorem replay0_75 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 75 []).getD j.val 0) c = true :=
  ⟨w75,by decide +kernel⟩

theorem replay1_75 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 75 []).getD j.val 0) c = true :=
  ⟨w75,by decide +kernel⟩

private def w76 : List Finish :=
  [.cut [13,7],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [9,15,19],
    .cut [10,16,7],
    .cut [11,13,15],
    .cut [11,13,15],
    .cut [11,13,15],
    .cut [11,13,15],
    .cut [14,20,7],
    .cut [9,15,19],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [19,7]]

theorem replay0_76 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 76 []).getD j.val 0) c = true :=
  ⟨w76,by decide +kernel⟩

theorem replay1_76 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 76 []).getD j.val 0) c = true :=
  ⟨w76,by decide +kernel⟩

private def w77 : List Finish :=
  [.cut [19,8],
    .cut [10,12,14],
    .cut [19,7,8],
    .cut [19,7,8],
    .cut [10,12,14],
    .cut [19,7]]

theorem replay0_77 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 77 []).getD j.val 0) c = true :=
  ⟨w77,by decide +kernel⟩

theorem replay1_77 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 77 []).getD j.val 0) c = true :=
  ⟨w77,by decide +kernel⟩

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
