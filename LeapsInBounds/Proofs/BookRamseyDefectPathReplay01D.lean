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

private def w78 : List Finish :=
  [.cut [13,7,8],
    .cut [11,13,15],
    .cut [13,7],
    .cut [13,8],
    .cut [11,13,15],
    .cut [13,7,8]]

theorem replay0_78 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 78 []).getD j.val 0) c = true :=
  ⟨w78,by decide +kernel⟩

theorem replay1_78 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 78 []).getD j.val 0) c = true :=
  ⟨w78,by decide +kernel⟩

private def w79 : List Finish :=
  [.cut [14,7],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [12,14,15],
    .cut [12,14,15],
    .cut [13,20,7],
    .cut [10,15,19],
    .cut [10,15,19],
    .cut [9,16,7],
    .cut [12,14,15],
    .cut [12,14,15],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [19,7]]

theorem replay0_79 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 79 []).getD j.val 0) c = true :=
  ⟨w79,by decide +kernel⟩

theorem replay1_79 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 79 []).getD j.val 0) c = true :=
  ⟨w79,by decide +kernel⟩

private def w80 : List Finish :=
  [.cut [19,8],
    .cut [19,7,8],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [19,7,8],
    .cut [19,7]]

theorem replay0_80 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 80 []).getD j.val 0) c = true :=
  ⟨w80,by decide +kernel⟩

theorem replay1_80 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 80 []).getD j.val 0) c = true :=
  ⟨w80,by decide +kernel⟩

private def w81 : List Finish :=
  [.cut [19,8],
    .cut [16,18,20],
    .cut [10,14,19],
    .cut [10,14,15],
    .cut [10,14,15],
    .cut [13,16,20],
    .cut [10,17,19],
    .cut [12,13,7],
    .cut [10,15,19],
    .cut [10,15,19],
    .cut [9,16,7],
    .cut [10,17,19],
    .cut [13,16,20],
    .cut [10,14,15],
    .cut [10,14,15],
    .cut [10,14,19],
    .cut [16,18,20],
    .cut [19,7]]

theorem replay0_81 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 81 []).getD j.val 0) c = true :=
  ⟨w81,by decide +kernel⟩

theorem replay1_81 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 81 []).getD j.val 0) c = true :=
  ⟨w81,by decide +kernel⟩

private def w82 : List Finish :=
  [.cut [19,8],
    .cut [19,7,8],
    .cut [10,17,19],
    .cut [10,17,19],
    .cut [19,7,8],
    .cut [19,7]]

theorem replay0_82 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 82 []).getD j.val 0) c = true :=
  ⟨w82,by decide +kernel⟩

theorem replay1_82 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 82 []).getD j.val 0) c = true :=
  ⟨w82,by decide +kernel⟩

private def w83 : List Finish :=
  [.cut [14,7],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [12,14,15],
    .cut [12,14,15],
    .cut [10,20,7],
    .cut [10,15,19],
    .cut [10,15,19],
    .cut [12,14,7],
    .cut [12,14,15],
    .cut [12,14,15],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [14,8]]

theorem replay0_83 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 83 []).getD j.val 0) c = true :=
  ⟨w83,by decide +kernel⟩

theorem replay1_83 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 83 []).getD j.val 0) c = true :=
  ⟨w83,by decide +kernel⟩

private def w84 : List Finish :=
  [.cut [13,14,7],
    .cut [10,14,7],
    .cut [10,14,19],
    .cut [10,14,15],
    .cut [10,14,15],
    .cut [14,15,19],
    .full 25 true,
    .cut [10,15,7],
    .cut [10,15,19],
    .cut [10,15,19],
    .cut [9,16,7],
    .full 25 false,
    .cut [14,15,19],
    .cut [10,14,15],
    .cut [10,14,15],
    .cut [10,14,19],
    .cut [9,13,7],
    .cut [9,19,7]]

theorem replay0_84 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 84 []).getD j.val 0) c = true :=
  ⟨w84,by decide +kernel⟩

theorem replay1_84 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 84 []).getD j.val 0) c = true :=
  ⟨w84,by decide +kernel⟩

private def w85 : List Finish :=
  [.cut [13,7],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [11,13,16],
    .cut [11,13,16],
    .cut [11,13,7],
    .cut [10,15,19],
    .cut [10,15,19],
    .cut [9,19,7],
    .cut [11,13,16],
    .cut [11,13,16],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [13,8]]

theorem replay0_85 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 85 []).getD j.val 0) c = true :=
  ⟨w85,by decide +kernel⟩

theorem replay1_85 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 85 []).getD j.val 0) c = true :=
  ⟨w85,by decide +kernel⟩

private def w86 : List Finish :=
  [.cut [11,13,16],
    .cut [13,7,8],
    .cut [13,7],
    .cut [13,8],
    .cut [13,7,8],
    .cut [11,13,16]]

theorem replay0_86 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 86 []).getD j.val 0) c = true :=
  ⟨w86,by decide +kernel⟩

theorem replay1_86 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 86 []).getD j.val 0) c = true :=
  ⟨w86,by decide +kernel⟩

private def w87 : List Finish :=
  []

theorem replay0_87 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 87 []).getD j.val 0) c = true :=
  ⟨w87,by decide +kernel⟩

theorem replay1_87 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 87 []).getD j.val 0) c = true :=
  ⟨w87,by decide +kernel⟩

private def w88 : List Finish :=
  []

theorem replay0_88 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 88 []).getD j.val 0) c = true :=
  ⟨w88,by decide +kernel⟩

theorem replay1_88 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 88 []).getD j.val 0) c = true :=
  ⟨w88,by decide +kernel⟩

private def w89 : List Finish :=
  [.cut [14,7],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,15,19],
    .cut [13,19,7],
    .cut [12,14,16],
    .cut [12,14,16],
    .cut [12,14,16],
    .cut [12,14,16],
    .cut [9,15,7],
    .cut [9,15,19],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [20,7]]

theorem replay0_89 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 89 []).getD j.val 0) c = true :=
  ⟨w89,by decide +kernel⟩

theorem replay1_89 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 89 []).getD j.val 0) c = true :=
  ⟨w89,by decide +kernel⟩

private def w90 : List Finish :=
  [.cut [20,8],
    .cut [20,7,8],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [20,7,8],
    .cut [20,7]]

theorem replay0_90 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 90 []).getD j.val 0) c = true :=
  ⟨w90,by decide +kernel⟩

theorem replay1_90 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 90 []).getD j.val 0) c = true :=
  ⟨w90,by decide +kernel⟩

private def w91 : List Finish :=
  [.cut [20,8],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [9,13,19],
    .cut [15,17,19],
    .cut [9,15,19],
    .cut [12,13,7],
    .cut [10,18,20],
    .cut [13,15,19],
    .cut [13,15,19],
    .cut [10,18,20],
    .cut [9,15,7],
    .cut [9,15,19],
    .cut [15,17,19],
    .cut [9,13,19],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [20,7]]

theorem replay0_91 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 91 []).getD j.val 0) c = true :=
  ⟨w91,by decide +kernel⟩

theorem replay1_91 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 91 []).getD j.val 0) c = true :=
  ⟨w91,by decide +kernel⟩

private def w92 : List Finish :=
  [.cut [20,8],
    .cut [20,7,8],
    .cut [10,18,20],
    .cut [10,18,20],
    .cut [20,7,8],
    .cut [20,7]]

theorem replay0_92 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 92 []).getD j.val 0) c = true :=
  ⟨w92,by decide +kernel⟩

theorem replay1_92 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 92 []).getD j.val 0) c = true :=
  ⟨w92,by decide +kernel⟩

private def w93 : List Finish :=
  [.cut [13,14,7],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [9,13,19],
    .cut [10,14,7],
    .cut [9,15,19],
    .cut [10,16,7],
    .full 26 true,
    .cut [13,15,19],
    .cut [13,15,19],
    .full 26 false,
    .cut [9,15,7],
    .cut [9,15,19],
    .cut [9,13,7],
    .cut [9,13,19],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [9,19,7]]

theorem replay0_93 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 93 []).getD j.val 0) c = true :=
  ⟨w93,by decide +kernel⟩

theorem replay1_93 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 93 []).getD j.val 0) c = true :=
  ⟨w93,by decide +kernel⟩

private def w94 : List Finish :=
  [.cut [14,7],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,15,19],
    .cut [10,19,7],
    .cut [12,14,16],
    .cut [12,14,16],
    .cut [12,14,16],
    .cut [12,14,16],
    .cut [12,14,7],
    .cut [9,15,19],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [9,11,13],
    .cut [14,8]]

theorem replay0_94 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 94 []).getD j.val 0) c = true :=
  ⟨w94,by decide +kernel⟩

theorem replay1_94 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 94 []).getD j.val 0) c = true :=
  ⟨w94,by decide +kernel⟩

private def w95 : List Finish :=
  [.cut [13,7],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [9,15,19],
    .cut [11,13,7],
    .cut [11,13,15],
    .cut [11,13,15],
    .cut [11,13,15],
    .cut [11,13,15],
    .cut [9,20,7],
    .cut [9,15,19],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [13,8]]

theorem replay0_95 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 95 []).getD j.val 0) c = true :=
  ⟨w95,by decide +kernel⟩

theorem replay1_95 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 95 []).getD j.val 0) c = true :=
  ⟨w95,by decide +kernel⟩

private def w96 : List Finish :=
  [.cut [13,7,8],
    .cut [11,13,15],
    .cut [13,7],
    .cut [13,8],
    .cut [11,13,15],
    .cut [13,7,8]]

theorem replay0_96 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 96 []).getD j.val 0) c = true :=
  ⟨w96,by decide +kernel⟩

theorem replay1_96 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 96 []).getD j.val 0) c = true :=
  ⟨w96,by decide +kernel⟩

private def w97 : List Finish :=
  []

theorem replay0_97 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 97 []).getD j.val 0) c = true :=
  ⟨w97,by decide +kernel⟩

theorem replay1_97 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 97 []).getD j.val 0) c = true :=
  ⟨w97,by decide +kernel⟩

private def w98 : List Finish :=
  []

theorem replay0_98 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 98 []).getD j.val 0) c = true :=
  ⟨w98,by decide +kernel⟩

theorem replay1_98 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 98 []).getD j.val 0) c = true :=
  ⟨w98,by decide +kernel⟩

private def w99 : List Finish :=
  [.cut [20,8],
    .cut [15,17,19],
    .cut [10,14,19],
    .cut [10,14,15],
    .cut [10,14,15],
    .cut [14,15,19],
    .cut [9,18,20],
    .cut [10,15,7],
    .cut [10,15,19],
    .cut [10,15,19],
    .cut [11,14,7],
    .cut [9,18,20],
    .cut [14,15,19],
    .cut [10,14,15],
    .cut [10,14,15],
    .cut [10,14,19],
    .cut [15,17,19],
    .cut [20,7]]

theorem replay0_99 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 99 []).getD j.val 0) c = true :=
  ⟨w99,by decide +kernel⟩

theorem replay1_99 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 99 []).getD j.val 0) c = true :=
  ⟨w99,by decide +kernel⟩

private def w100 : List Finish :=
  [.cut [20,8],
    .cut [9,18,20],
    .cut [20,7,8],
    .cut [20,7,8],
    .cut [9,18,20],
    .cut [20,7]]

theorem replay0_100 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 100 []).getD j.val 0) c = true :=
  ⟨w100,by decide +kernel⟩

theorem replay1_100 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 100 []).getD j.val 0) c = true :=
  ⟨w100,by decide +kernel⟩

private def w101 : List Finish :=
  [.cut [13,7],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [11,13,16],
    .cut [11,13,16],
    .cut [10,15,7],
    .cut [10,15,19],
    .cut [10,15,19],
    .cut [14,19,7],
    .cut [11,13,16],
    .cut [11,13,16],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [10,12,14],
    .cut [20,7]]

theorem replay0_101 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 101 []).getD j.val 0) c = true :=
  ⟨w101,by decide +kernel⟩

theorem replay1_101 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 101 []).getD j.val 0) c = true :=
  ⟨w101,by decide +kernel⟩

private def w102 : List Finish :=
  [.cut [20,8],
    .cut [10,12,14],
    .cut [20,7,8],
    .cut [20,7,8],
    .cut [10,12,14],
    .cut [20,7]]

theorem replay0_102 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 102 []).getD j.val 0) c = true :=
  ⟨w102,by decide +kernel⟩

theorem replay1_102 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 102 []).getD j.val 0) c = true :=
  ⟨w102,by decide +kernel⟩

private def w103 : List Finish :=
  [.cut [11,13,16],
    .cut [13,7,8],
    .cut [13,7],
    .cut [13,8],
    .cut [13,7,8],
    .cut [11,13,16]]

theorem replay0_103 : ∃ c, checkFinish twelve[0] survivor0Full
    (fun j => (survivor0Rows.getD 103 []).getD j.val 0) c = true :=
  ⟨w103,by decide +kernel⟩

theorem replay1_103 : ∃ c, checkFinish twelve[1] survivor1Full
    (fun j => (survivor1Rows.getD 103 []).getD j.val 0) c = true :=
  ⟨w103,by decide +kernel⟩

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
