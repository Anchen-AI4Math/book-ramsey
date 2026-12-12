module
public import LeapsInBounds.Proofs.BookRamseyDefectCore
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple

variable {r d : Mat}

abbrev Tab := Fin 15 → Fin 15 → ℤ

structure Sheet (a : Tab) : Prop where
  bin1_4 : a 1 4 = 0 ∨ a 1 4 = 1
  bin1_5 : a 1 5 = 0 ∨ a 1 5 = 1
  bin1_6 : a 1 6 = 0 ∨ a 1 6 = 1
  bin1_7 : a 1 7 = 0 ∨ a 1 7 = 1
  bin1_8 : a 1 8 = 0 ∨ a 1 8 = 1
  bin1_9 : a 1 9 = 0 ∨ a 1 9 = 1
  bin2_3 : a 2 3 = 0 ∨ a 2 3 = 1
  bin2_4 : a 2 4 = 0 ∨ a 2 4 = 1
  bin2_5 : a 2 5 = 0 ∨ a 2 5 = 1
  bin2_6 : a 2 6 = 0 ∨ a 2 6 = 1
  bin2_7 : a 2 7 = 0 ∨ a 2 7 = 1
  bin2_8 : a 2 8 = 0 ∨ a 2 8 = 1
  bin2_9 : a 2 9 = 0 ∨ a 2 9 = 1
  bin3_7 : a 3 7 = 0 ∨ a 3 7 = 1
  bin3_8 : a 3 8 = 0 ∨ a 3 8 = 1
  bin3_9 : a 3 9 = 0 ∨ a 3 9 = 1
  bin4_7 : a 4 7 = 0 ∨ a 4 7 = 1
  bin4_8 : a 4 8 = 0 ∨ a 4 8 = 1
  bin4_9 : a 4 9 = 0 ∨ a 4 9 = 1
  bin5_7 : a 5 7 = 0 ∨ a 5 7 = 1
  bin5_8 : a 5 8 = 0 ∨ a 5 8 = 1
  bin5_9 : a 5 9 = 0 ∨ a 5 9 = 1
  bin6_7 : a 6 7 = 0 ∨ a 6 7 = 1
  bin6_8 : a 6 8 = 0 ∨ a 6 8 = 1
  bin6_9 : a 6 9 = 0 ∨ a 6 9 = 1
  bin7_12 : a 7 12 = 0 ∨ a 7 12 = 1
  bin8_12 : a 8 12 = 0 ∨ a 8 12 = 1
  bin9_12 : a 9 12 = 0 ∨ a 9 12 = 1
  bin7_13 : a 7 13 = 0 ∨ a 7 13 = 1
  bin8_13 : a 8 13 = 0 ∨ a 8 13 = 1
  bin9_13 : a 9 13 = 0 ∨ a 9 13 = 1
  bin1_14 : a 1 14 = 0 ∨ a 1 14 = 1
  bin2_14 : a 2 14 = 0 ∨ a 2 14 = 1
  bin3_14 : a 3 14 = 0 ∨ a 3 14 = 1
  bin4_14 : a 4 14 = 0 ∨ a 4 14 = 1
  bin5_14 : a 5 14 = 0 ∨ a 5 14 = 1
  bin6_14 : a 6 14 = 0 ∨ a 6 14 = 1
  bin7_14 : a 7 14 = 0 ∨ a 7 14 = 1
  bin9_14 : a 9 14 = 0 ∨ a 9 14 = 1
  bin0_9 : a 0 9 = 0 ∨ a 0 9 = 1
  bin4_5 : a 4 5 = 0 ∨ a 4 5 = 1
  bin1_2 : a 1 2 = 0 ∨ a 1 2 = 1
  bin0_7 : a 0 7 = 0 ∨ a 0 7 = 1
  bin0_8 : a 0 8 = 0 ∨ a 0 8 = 1
  edge0_3 : a 0 3 = 1
  edge0_4 : a 0 4 = 1
  edge0_5 : a 0 5 = 1
  edge0_6 : a 0 6 = 1
  edge0_12 : a 0 12 = 1
  edge0_13 : a 0 13 = 1
  edge1_10 : a 1 10 = 1
  edge1_11 : a 1 11 = 1
  edge1_12 : a 1 12 = 1
  edge1_13 : a 1 13 = 1
  edge2_10 : a 2 10 = 1
  edge2_11 : a 2 11 = 1
  edge2_12 : a 2 12 = 1
  edge2_13 : a 2 13 = 1
  edge1_3 : a 1 3 = 1
  edge3_4 : a 3 4 = 1
  edge7_8 : a 7 8 = 1
  edge7_9 : a 7 9 = 1
  edge8_14 : a 8 14 = 1
  edge3_5 : a 3 5 = 1
  edge3_10 : a 3 10 = 1
  edge5_12 : a 5 12 = 1
  edge8_10 : a 8 10 = 1
  edge4_6 : a 4 6 = 1
  edge4_11 : a 4 11 = 1
  edge6_13 : a 6 13 = 1
  edge9_11 : a 9 11 = 1
  row1_3 : a 1 3 + a 1 4 + a 1 5 + a 1 6 = 2
  row1_7 : a 1 7 + a 1 8 + a 1 9 = 1
  row2_3 : a 2 3 + a 2 4 + a 2 5 + a 2 6 = 2
  row2_7 : a 2 7 + a 2 8 + a 2 9 = 1
  row3_1 : a 1 3 + a 2 3 = 1
  row4_1 : a 1 4 + a 2 4 = 1
  row5_1 : a 1 5 + a 2 5 = 1
  row6_1 : a 1 6 + a 2 6 = 1
  row3_7 : a 3 7 + a 3 8 + a 3 9 = 1
  row4_7 : a 4 7 + a 4 8 + a 4 9 = 1
  row5_7 : a 5 7 + a 5 8 + a 5 9 = 2
  row6_7 : a 6 7 + a 6 8 + a 6 9 = 2
  row7_1 : a 1 7 + a 2 7 + a 3 7 + a 4 7 + a 5 7 + a 6 7 = 2
  row8_1 : a 1 8 + a 2 8 + a 3 8 + a 4 8 + a 5 8 + a 6 8 = 3
  row9_1 : a 1 9 + a 2 9 + a 3 9 + a 4 9 + a 5 9 + a 6 9 = 3
  row12_7 : a 7 12 + a 8 12 + a 9 12 = 1
  row13_7 : a 7 13 + a 8 13 + a 9 13 = 1
  row14_1 : a 1 14 + a 2 14 + a 3 14 + a 4 14 + a 5 14 + a 6 14 + a 7 14 + a 8 14 + a 9 14 = 3
  cap0 : 2 * a 4 9 + (a 3 4 + a 3 9 - 1) + (a 4 6 + a 6 9 - 1) + (a 4 11 + a 9 11 - 1) ≤ 4
  cap1 : 2 * a 6 13 + (a 0 6 + a 0 13 - 1) + (a 2 6 + a 2 13 - 1) + (a 6 9 + a 9 13 - 1) ≤ 4
  cap2 : 2 * a 7 8 + (a 5 7 + a 5 8 - 1) + (a 7 14 + a 8 14 - 1) ≤ 3
  cap3 : 2 * a 6 13 + (a 0 6 + a 0 13 - 1) + (a 2 6 + a 2 13 - 1) + (a 6 7 + a 7 13 - 1) ≤ 4
  cap4 : 2 * a 8 10 + (a 2 8 + a 2 10 - 1) + (a 3 8 + a 3 10 - 1) ≤ 3
  cap5 : 2 * a 2 8 + (a 2 4 + a 4 8 - 1) + (a 2 5 + a 5 8 - 1) + (a 2 7 + a 7 8 - 1) + (a 2 10 + a 8 10 - 1) + (a 2 13 + a 8 13 - 1) ≤ 4
  cap6 : 2 * a 6 13 + (a 0 6 + a 0 13 - 1) + (a 1 6 + a 1 13 - 1) + (a 6 9 + a 9 13 - 1) ≤ 4
  cap7 : 2 * a 0 9 + (a 0 3 + a 3 9 - 1) + (a 0 4 + a 4 9 - 1) + (a 0 5 + a 5 9 - 1) + (a 0 13 + a 9 13 - 1) ≤ 3
  cap8 : 2 * a 5 12 + (a 0 5 + a 0 12 - 1) + (a 2 5 + a 2 12 - 1) + (a 5 7 + a 7 12 - 1) ≤ 4
  cap9 : 2 * a 9 11 + (a 2 9 + a 2 11 - 1) + (a 4 9 + a 4 11 - 1) ≤ 3
  cap10 : 2 * a 2 8 + (a 2 6 + a 6 8 - 1) + (a 2 10 + a 8 10 - 1) + (a 2 12 + a 8 12 - 1) ≤ 4
  cap11 : 2 * a 6 13 + (a 0 6 + a 0 13 - 1) + (a 1 6 + a 1 13 - 1) + (a 6 8 + a 8 13 - 1) ≤ 4
  cap12 : 2 * a 2 9 + (a 2 5 + a 5 9 - 1) + (a 2 6 + a 6 9 - 1) + (a 2 7 + a 7 9 - 1) + (a 2 11 + a 9 11 - 1) + (a 2 12 + a 9 12 - 1) ≤ 4
  cap13 : 2 * a 5 12 + (a 0 5 + a 0 12 - 1) + (a 2 5 + a 2 12 - 1) + (a 5 9 + a 9 12 - 1) ≤ 4
  cap14 : 2 * a 6 7 + (a 2 6 + a 2 7 - 1) + (a 4 6 + a 4 7 - 1) + (a 6 8 + a 7 8 - 1) + (a 6 9 + a 7 9 - 1) + (a 6 13 + a 7 13 - 1) ≤ 4
  cap15 : 2 * a 4 5 + (a 0 4 + a 0 5 - 1) + (a 2 4 + a 2 5 - 1) + (a 3 4 + a 3 5 - 1) + (a 4 8 + a 5 8 - 1) + (a 4 14 + a 5 14 - 1) ≤ 4
  cap16 : 2 * a 6 13 + (a 0 6 + a 0 13 - 1) + (a 1 6 + a 1 13 - 1) + (a 6 7 + a 7 13 - 1) ≤ 4
  cap17 : 2 * a 5 12 + (a 0 5 + a 0 12 - 1) + (a 2 5 + a 2 12 - 1) + (a 5 8 + a 8 12 - 1) ≤ 4
  cap18 : 2 * a 8 10 + (a 1 8 + a 1 10 - 1) + (a 3 8 + a 3 10 - 1) ≤ 3
  cap19 : 2 * a 2 7 + (a 2 4 + a 4 7 - 1) + (a 2 12 + a 7 12 - 1) + (a 2 13 + a 7 13 - 1) ≤ 4
  cap20 : 2 * a 2 8 + (a 2 5 + a 5 8 - 1) + (a 2 6 + a 6 8 - 1) + (a 2 7 + a 7 8 - 1) + (a 2 10 + a 8 10 - 1) + (a 2 13 + a 8 13 - 1) ≤ 4
  cap21 : 2 * a 5 7 + (a 2 5 + a 2 7 - 1) + (a 3 5 + a 3 7 - 1) + (a 5 8 + a 7 8 - 1) + (a 5 9 + a 7 9 - 1) + (a 5 12 + a 7 12 - 1) ≤ 4
  cap22 : 2 * a 6 13 + (a 0 6 + a 0 13 - 1) + (a 2 6 + a 2 13 - 1) + (a 6 8 + a 8 13 - 1) ≤ 4
  cap23 : 2 * a 1 2 + (a 1 7 + a 2 7 - 1) + (a 1 10 + a 2 10 - 1) + (a 1 11 + a 2 11 - 1) + (a 1 12 + a 2 12 - 1) + (a 1 13 + a 2 13 - 1) ≤ 4
  cap24 : 2 * a 2 9 + (a 2 5 + a 5 9 - 1) + (a 2 11 + a 9 11 - 1) + (a 2 13 + a 9 13 - 1) ≤ 4
  cap25 : 2 * a 2 6 + (a 2 4 + a 4 6 - 1) + (a 2 8 + a 6 8 - 1) + (a 2 13 + a 6 13 - 1) ≤ 4
  cap26 : 2 * a 3 5 + (a 0 3 + a 0 5 - 1) + (a 1 3 + a 1 5 - 1) + (a 3 9 + a 5 9 - 1) ≤ 4
  cap27 : 2 * a 4 6 + (a 0 4 + a 0 6 - 1) + (a 2 4 + a 2 6 - 1) + (a 4 8 + a 6 8 - 1) ≤ 4
  cap28 : 2 * a 1 5 + (a 1 3 + a 3 5 - 1) + (a 1 8 + a 5 8 - 1) + (a 1 12 + a 5 12 - 1) ≤ 4
  cap29 : 2 * a 2 6 + (a 2 4 + a 4 6 - 1) + (a 2 9 + a 6 9 - 1) + (a 2 13 + a 6 13 - 1) ≤ 4
  cap30 : 2 * a 3 8 + (a 1 3 + a 1 8 - 1) + (a 3 4 + a 4 8 - 1) + (a 3 5 + a 5 8 - 1) + (a 3 7 + a 7 8 - 1) + (a 3 10 + a 8 10 - 1) ≤ 4
  cap31 : 2 * a 0 7 + (a 0 3 + a 3 7 - 1) + (a 0 4 + a 4 7 - 1) + (a 0 12 + a 7 12 - 1) + (a 0 13 + a 7 13 - 1) ≤ 3
  cap32 : 2 * a 2 8 + (a 2 4 + a 4 8 - 1) + (a 2 10 + a 8 10 - 1) + (a 2 12 + a 8 12 - 1) ≤ 4
  cap33 : 2 * a 9 11 + (a 1 9 + a 1 11 - 1) + (a 2 9 + a 2 11 - 1) ≤ 3
  cap34 : 2 * a 6 7 + (a 1 6 + a 1 7 - 1) + (a 4 6 + a 4 7 - 1) + (a 6 8 + a 7 8 - 1) + (a 6 9 + a 7 9 - 1) + (a 6 13 + a 7 13 - 1) ≤ 4
  cap35 : 2 * a 1 9 + (a 1 3 + a 3 9 - 1) + (a 1 11 + a 9 11 - 1) + (a 1 13 + a 9 13 - 1) ≤ 4
  cap36 : 2 * a 1 7 + (a 1 3 + a 3 7 - 1) + (a 1 12 + a 7 12 - 1) + (a 1 13 + a 7 13 - 1) ≤ 4
  cap37 : 2 * a 4 9 + (a 2 4 + a 2 9 - 1) + (a 3 4 + a 3 9 - 1) + (a 4 6 + a 6 9 - 1) + (a 4 7 + a 7 9 - 1) + (a 4 11 + a 9 11 - 1) ≤ 4
  cap38 : 2 * a 9 11 + (a 1 9 + a 1 11 - 1) + (a 4 9 + a 4 11 - 1) ≤ 3
  cap39 : 2 * a 1 9 + (a 1 3 + a 3 9 - 1) + (a 1 6 + a 6 9 - 1) + (a 1 7 + a 7 9 - 1) + (a 1 11 + a 9 11 - 1) + (a 1 12 + a 9 12 - 1) ≤ 4
  cap40 : 2 * a 1 4 + (a 1 3 + a 3 4 - 1) + (a 1 8 + a 4 8 - 1) + (a 1 11 + a 4 11 - 1) ≤ 4
  cap41 : 2 * a 1 8 + (a 1 10 + a 8 10 - 1) + (a 1 13 + a 8 13 - 1) + (a 1 14 + a 8 14 - 1) ≤ 4
  cap42 : 2 * a 1 8 + (a 1 6 + a 6 8 - 1) + (a 1 10 + a 8 10 - 1) + (a 1 12 + a 8 12 - 1) ≤ 4
  cap43 : 2 * a 0 8 + (a 0 3 + a 3 8 - 1) + (a 0 4 + a 4 8 - 1) + (a 0 6 + a 6 8 - 1) + (a 0 12 + a 8 12 - 1) ≤ 3
  cap44 : 2 * a 5 9 + (a 2 5 + a 2 9 - 1) + (a 3 5 + a 3 9 - 1) + (a 5 7 + a 7 9 - 1) + (a 5 12 + a 9 12 - 1) + (a 5 14 + a 9 14 - 1) ≤ 4
  cap45 : 2 * a 6 8 + (a 1 6 + a 1 8 - 1) + (a 4 6 + a 4 8 - 1) + (a 6 7 + a 7 8 - 1) + (a 6 13 + a 8 13 - 1) + (a 6 14 + a 8 14 - 1) ≤ 4
  cap46 : 2 * a 2 8 + (a 2 4 + a 4 8 - 1) + (a 2 5 + a 5 8 - 1) + (a 2 10 + a 8 10 - 1) + (a 2 13 + a 8 13 - 1) + (a 2 14 + a 8 14 - 1) ≤ 4
  cap47 : 2 * a 3 8 + (a 1 3 + a 1 8 - 1) + (a 3 4 + a 4 8 - 1) + (a 3 5 + a 5 8 - 1) + (a 3 10 + a 8 10 - 1) + (a 3 14 + a 8 14 - 1) ≤ 4
  cap48 : 2 * a 4 9 + (a 2 4 + a 2 9 - 1) + (a 3 4 + a 3 9 - 1) + (a 4 6 + a 6 9 - 1) + (a 4 11 + a 9 11 - 1) + (a 4 14 + a 9 14 - 1) ≤ 4

namespace Sheet
variable {a : Tab} (H : Sheet a)
private theorem bounds {x : ℤ} (h : x = 0 ∨ x = 1) : 0 ≤ x ∧ x ≤ 1 := by omega

include H

private theorem clash0 (v3_9 : a 3 9 = 1) (v4_9 : a 4 9 = 1) (v5_9 : a 5 9 = 1) (v9_13 : a 9 13 = 1) : False := by
  have := H.cap7
  have := bounds H.bin0_9
  have := H.edge0_3
  have := H.edge0_4
  have := H.edge0_5
  have := H.edge0_13
  omega

private theorem clash1 (v1_9 : a 1 9 = 0) (v2_9 : a 2 9 = 0) (v3_9 : a 3 9 = 0) (v6_9 : a 6 9 = 0) : False := by
  have := H.row9_1
  have := bounds H.bin4_9
  have := bounds H.bin5_9
  omega

private theorem clash2 (v1_9 : a 1 9 = 0) (v2_9 : a 2 9 = 0) (v4_9 : a 4 9 = 0) (v6_9 : a 6 9 = 0) : False := by
  have := H.row9_1
  have := bounds H.bin3_9
  have := bounds H.bin5_9
  omega

private theorem clash3 (v2_9 : a 2 9 = 0) (v3_9 : a 3 9 = 0) (v4_9 : a 4 9 = 0) (v6_9 : a 6 9 = 0) : False := by
  have := H.row9_1
  have := bounds H.bin1_9
  have := bounds H.bin5_9
  omega

private theorem clash4 (v1_9 : a 1 9 = 1) (v4_9 : a 4 9 = 1) : False := by
  have := H.cap38
  have := H.edge9_11
  have := H.edge1_11
  have := H.edge4_11
  omega

private theorem clash5 (v3_9 : a 3 9 = 1) (v9_13 : a 9 13 = 1) (v1_9 : a 1 9 = 1) : False := by
  have := H.cap35
  have := H.edge1_3
  have := H.edge1_11
  have := H.edge9_11
  have := H.edge1_13
  omega

private theorem clash6 (v2_5 : a 2 5 = 1) (v5_9 : a 5 9 = 1) (v9_13 : a 9 13 = 1) (v2_9 : a 2 9 = 1) : False := by
  have := H.cap24
  have := H.edge2_11
  have := H.edge9_11
  have := H.edge2_13
  omega

private theorem clash7 (v7_13 : a 7 13 = 0) (v8_13 : a 8 13 = 0) (v9_13 : a 9 13 = 0) : False := by
  have := H.row13_7
  omega

private theorem clash8 (v1_6 : a 1 6 = 1) (v6_7 : a 6 7 = 1) (v7_13 : a 7 13 = 1) : False := by
  have := H.cap16
  have := H.edge6_13
  have := H.edge0_6
  have := H.edge0_13
  have := H.edge1_13
  omega

private theorem clash9 (v1_6 : a 1 6 = 1) (v6_8 : a 6 8 = 1) (v8_13 : a 8 13 = 1) : False := by
  have := H.cap11
  have := H.edge6_13
  have := H.edge0_6
  have := H.edge0_13
  have := H.edge1_13
  omega

private theorem clash10 (v6_7 : a 6 7 = 0) (v6_9 : a 6 9 = 0) : False := by
  have := H.row6_7
  have := bounds H.bin6_8
  omega

private theorem clash11 (v6_8 : a 6 8 = 0) (v6_9 : a 6 9 = 0) : False := by
  have := H.row6_7
  have := bounds H.bin6_7
  omega

private theorem clash12 (v3_7 : a 3 7 = 1) (v4_7 : a 4 7 = 1) (v7_12 : a 7 12 = 1) (v7_13 : a 7 13 = 1) : False := by
  have := H.cap31
  have := bounds H.bin0_7
  have := H.edge0_3
  have := H.edge0_4
  have := H.edge0_12
  have := H.edge0_13
  omega

private theorem clash13 (v1_7 : a 1 7 = 0) (v2_7 : a 2 7 = 0) (v3_7 : a 3 7 = 0) (v5_7 : a 5 7 = 0) (v6_7 : a 6 7 = 0) : False := by
  have := H.row7_1
  have := bounds H.bin4_7
  omega

private theorem clash14 (v1_7 : a 1 7 = 0) (v2_7 : a 2 7 = 0) (v4_7 : a 4 7 = 0) (v5_7 : a 5 7 = 0) (v6_7 : a 6 7 = 0) : False := by
  have := H.row7_1
  have := bounds H.bin3_7
  omega

private theorem clash15 (v1_7 : a 1 7 = 0) (v3_7 : a 3 7 = 0) (v4_7 : a 4 7 = 0) (v5_7 : a 5 7 = 0) (v6_7 : a 6 7 = 0) : False := by
  have := H.row7_1
  have := bounds H.bin2_7
  omega

private theorem clash16 (v2_5 : a 2 5 = 1) (v2_7 : a 2 7 = 1) (v3_7 : a 3 7 = 1) (v5_8 : a 5 8 = 1) (v5_9 : a 5 9 = 1) (v7_12 : a 7 12 = 1) : False := by
  have := H.cap21
  have := bounds H.bin5_7
  have := H.edge3_5
  have := H.edge7_8
  have := H.edge7_9
  have := H.edge5_12
  omega

private theorem clash17 (v2_4 : a 2 4 = 1) (v4_7 : a 4 7 = 1) (v7_12 : a 7 12 = 1) (v7_13 : a 7 13 = 1) (v2_7 : a 2 7 = 1) : False := by
  have := H.cap19
  have := H.edge2_12
  have := H.edge2_13
  omega

private theorem clash18 (v2_7 : a 2 7 = 0) (v3_7 : a 3 7 = 0) (v4_7 : a 4 7 = 0) (v5_7 : a 5 7 = 0) (v6_7 : a 6 7 = 0) : False := by
  have := H.row7_1
  have := bounds H.bin1_7
  omega

private theorem clash19 (v3_7 : a 3 7 = 1) (v7_12 : a 7 12 = 1) (v7_13 : a 7 13 = 1) (v1_7 : a 1 7 = 1) : False := by
  have := H.cap36
  have := H.edge1_3
  have := H.edge1_12
  have := H.edge1_13
  omega

private theorem clash20 (v1_6 : a 1 6 = 1) (v1_7 : a 1 7 = 1) (v4_7 : a 4 7 = 1) (v6_8 : a 6 8 = 1) (v6_9 : a 6 9 = 1) (v7_13 : a 7 13 = 1) : False := by
  have := H.cap34
  have := bounds H.bin6_7
  have := H.edge4_6
  have := H.edge7_8
  have := H.edge7_9
  have := H.edge6_13
  omega

private theorem clash21 (v1_7 : a 1 7 = 1) (v2_7 : a 2 7 = 1) : False := by
  have := H.cap23
  have := bounds H.bin1_2
  have := H.edge1_10
  have := H.edge2_10
  have := H.edge1_11
  have := H.edge2_11
  have := H.edge1_12
  have := H.edge2_12
  have := H.edge1_13
  have := H.edge2_13
  omega

private theorem clash22 (v6_7 : a 6 7 = 0) (v6_8 : a 6 8 = 0) : False := by
  have := H.row6_7
  have := bounds H.bin6_9
  omega

private theorem clash23 (v4_8 : a 4 8 = 1) (v5_8 : a 5 8 = 1) (v3_8 : a 3 8 = 1) : False := by
  have := H.cap30
  have := H.edge1_3
  have := bounds H.bin1_8
  have := H.edge3_4
  have := H.edge3_5
  have := bounds H.bin3_7
  have := H.edge7_8
  have := H.edge3_10
  have := H.edge8_10
  omega

private theorem clash24 (v1_8 : a 1 8 = 0) (v2_8 : a 2 8 = 0) (v3_8 : a 3 8 = 0) (v6_8 : a 6 8 = 0) : False := by
  have := H.row8_1
  have := bounds H.bin4_8
  have := bounds H.bin5_8
  omega

private theorem clash25 (v1_8 : a 1 8 = 0) (v2_8 : a 2 8 = 0) (v4_8 : a 4 8 = 0) (v6_8 : a 6 8 = 0) : False := by
  have := H.row8_1
  have := bounds H.bin3_8
  have := bounds H.bin5_8
  omega

private theorem clash26 (v1_7 : a 1 7 = 0) (v2_7 : a 2 7 = 0) (v3_7 : a 3 7 = 0) (v4_7 : a 4 7 = 0) (v5_7 : a 5 7 = 0) : False := by
  have := H.row7_1
  have := bounds H.bin6_7
  omega

private theorem clash27 (v4_7 : a 4 7 = 1) (v4_8 : a 4 8 = 1) : False := by
  have := H.row4_7
  have := bounds H.bin4_9
  omega

private theorem clash28 (v1_8 : a 1 8 = 1) (v4_8 : a 4 8 = 1) (v5_8 : a 5 8 = 1) (v3_7 : a 3 7 = 1) : False := by
  have := H.cap30
  have := bounds H.bin3_8
  have := H.edge1_3
  have := H.edge3_4
  have := H.edge3_5
  have := H.edge7_8
  have := H.edge3_10
  have := H.edge8_10
  omega

private theorem clash29 (v2_4 : a 2 4 = 1) (v4_8 : a 4 8 = 1) (v2_5 : a 2 5 = 1) (v5_8 : a 5 8 = 1) (v2_7 : a 2 7 = 1) (v8_13 : a 8 13 = 1) : False := by
  have := H.cap5
  have := bounds H.bin2_8
  have := H.edge7_8
  have := H.edge2_10
  have := H.edge8_10
  have := H.edge2_13
  omega

private theorem clash30 (v2_8 : a 2 8 = 0) (v3_8 : a 3 8 = 0) (v4_8 : a 4 8 = 0) (v6_8 : a 6 8 = 0) : False := by
  have := H.row8_1
  have := bounds H.bin1_8
  have := bounds H.bin5_8
  omega

private theorem clash31 (v1_8 : a 1 8 = 1) (v3_8 : a 3 8 = 1) : False := by
  have := H.cap18
  have := H.edge8_10
  have := H.edge1_10
  have := H.edge3_10
  omega

private theorem clash32 (v1_7 : a 1 7 = 1) (v1_8 : a 1 8 = 1) : False := by
  have := H.row1_7
  have := bounds H.bin1_9
  omega

private theorem clash33 (v2_4 : a 2 4 = 1) (v2_5 : a 2 5 = 1) (v5_8 : a 5 8 = 1) (v8_13 : a 8 13 = 1) (v2_8 : a 2 8 = 1) : False := by
  have := H.cap5
  have := bounds H.bin4_8
  have := bounds H.bin2_7
  have := H.edge7_8
  have := H.edge2_10
  have := H.edge8_10
  have := H.edge2_13
  omega

private theorem clash34 (v6_7 : a 6 7 = 1) (v6_8 : a 6 8 = 1) (v6_9 : a 6 9 = 1) : False := by
  have := H.row6_7
  omega

private theorem clash35 (v1_6 : a 1 6 = 1) (v6_9 : a 6 9 = 1) (v9_13 : a 9 13 = 1) : False := by
  have := H.cap6
  have := H.edge6_13
  have := H.edge0_6
  have := H.edge0_13
  have := H.edge1_13
  omega

private theorem clash36 (v7_12 : a 7 12 = 0) (v8_12 : a 8 12 = 0) (v9_12 : a 9 12 = 0) : False := by
  have := H.row12_7
  omega

private theorem clash37 (v2_5 : a 2 5 = 1) (v5_8 : a 5 8 = 1) (v8_12 : a 8 12 = 1) : False := by
  have := H.cap17
  have := H.edge5_12
  have := H.edge0_5
  have := H.edge0_12
  have := H.edge2_12
  omega

private theorem clash38 (v2_5 : a 2 5 = 1) (v5_9 : a 5 9 = 1) (v9_12 : a 9 12 = 1) : False := by
  have := H.cap13
  have := H.edge5_12
  have := H.edge0_5
  have := H.edge0_12
  have := H.edge2_12
  omega

private theorem clash39 (v5_7 : a 5 7 = 0) (v5_8 : a 5 8 = 0) : False := by
  have := H.row5_7
  have := bounds H.bin5_9
  omega

private theorem clash40 (v5_7 : a 5 7 = 0) (v5_9 : a 5 9 = 0) : False := by
  have := H.row5_7
  have := bounds H.bin5_8
  omega

private theorem clash41 (v3_8 : a 3 8 = 1) (v4_8 : a 4 8 = 1) (v6_8 : a 6 8 = 1) (v8_12 : a 8 12 = 1) : False := by
  have := H.cap43
  have := bounds H.bin0_8
  have := H.edge0_3
  have := H.edge0_4
  have := H.edge0_6
  have := H.edge0_12
  omega

private theorem clash42 (v1_8 : a 1 8 = 0) (v2_8 : a 2 8 = 0) (v3_8 : a 3 8 = 0) (v5_8 : a 5 8 = 0) : False := by
  have := H.row8_1
  have := bounds H.bin4_8
  have := bounds H.bin6_8
  omega

private theorem clash43 (v1_8 : a 1 8 = 0) (v2_8 : a 2 8 = 0) (v4_8 : a 4 8 = 0) (v5_8 : a 5 8 = 0) : False := by
  have := H.row8_1
  have := bounds H.bin3_8
  have := bounds H.bin6_8
  omega

private theorem clash44 (v1_8 : a 1 8 = 0) (v3_8 : a 3 8 = 0) (v4_8 : a 4 8 = 0) (v5_8 : a 5 8 = 0) : False := by
  have := H.row8_1
  have := bounds H.bin2_8
  have := bounds H.bin6_8
  omega

private theorem clash45 (v2_4 : a 2 4 = 1) (v4_8 : a 4 8 = 1) (v8_12 : a 8 12 = 1) (v2_8 : a 2 8 = 1) : False := by
  have := H.cap32
  have := H.edge2_10
  have := H.edge8_10
  have := H.edge2_12
  omega

private theorem clash46 (v2_8 : a 2 8 = 1) (v3_8 : a 3 8 = 1) : False := by
  have := H.cap4
  have := H.edge8_10
  have := H.edge2_10
  have := H.edge3_10
  omega

private theorem clash47 (v1_6 : a 1 6 = 1) (v6_8 : a 6 8 = 1) (v8_12 : a 8 12 = 1) (v1_8 : a 1 8 = 1) : False := by
  have := H.cap42
  have := H.edge1_10
  have := H.edge8_10
  have := H.edge1_12
  omega

private theorem clash48 (v5_8 : a 5 8 = 0) (v5_9 : a 5 9 = 0) : False := by
  have := H.row5_7
  have := bounds H.bin5_7
  omega

private theorem clash49 (v1_7 : a 1 7 = 0) (v2_7 : a 2 7 = 0) (v3_7 : a 3 7 = 0) (v4_7 : a 4 7 = 0) (v6_7 : a 6 7 = 0) : False := by
  have := H.row7_1
  have := bounds H.bin5_7
  omega

private theorem clash50 (v3_7 : a 3 7 = 1) (v3_9 : a 3 9 = 1) : False := by
  have := H.row3_7
  have := bounds H.bin3_8
  omega

private theorem clash51 (v3_9 : a 3 9 = 1) (v1_6 : a 1 6 = 1) (v6_9 : a 6 9 = 1) (v1_7 : a 1 7 = 1) (v9_12 : a 9 12 = 1) : False := by
  have := H.cap39
  have := bounds H.bin1_9
  have := H.edge1_3
  have := H.edge7_9
  have := H.edge1_11
  have := H.edge9_11
  have := H.edge1_12
  omega

private theorem clash52 (v2_4 : a 2 4 = 1) (v2_9 : a 2 9 = 1) (v3_9 : a 3 9 = 1) (v6_9 : a 6 9 = 1) (v4_7 : a 4 7 = 1) : False := by
  have := H.cap37
  have := bounds H.bin4_9
  have := H.edge3_4
  have := H.edge4_6
  have := H.edge7_9
  have := H.edge4_11
  have := H.edge9_11
  omega

private theorem clash53 (v2_5 : a 2 5 = 1) (v6_9 : a 6 9 = 1) (v2_7 : a 2 7 = 1) (v9_12 : a 9 12 = 1) (v2_9 : a 2 9 = 1) : False := by
  have := H.cap12
  have := bounds H.bin5_9
  have := bounds H.bin2_6
  have := H.edge7_9
  have := H.edge2_11
  have := H.edge9_11
  have := H.edge2_12
  omega

private theorem clash54 (v1_9 : a 1 9 = 0) (v2_9 : a 2 9 = 0) (v4_9 : a 4 9 = 0) (v5_9 : a 5 9 = 0) : False := by
  have := H.row9_1
  have := bounds H.bin3_9
  have := bounds H.bin6_9
  omega

private theorem clash55 (v1_9 : a 1 9 = 0) (v3_9 : a 3 9 = 0) (v4_9 : a 4 9 = 0) (v5_9 : a 5 9 = 0) : False := by
  have := H.row9_1
  have := bounds H.bin2_9
  have := bounds H.bin6_9
  omega

private theorem clash56 (v1_6 : a 1 6 = 1) (v6_9 : a 6 9 = 1) (v9_12 : a 9 12 = 1) (v1_9 : a 1 9 = 1) : False := by
  have := H.cap39
  have := H.edge1_3
  have := bounds H.bin3_9
  have := bounds H.bin1_7
  have := H.edge7_9
  have := H.edge1_11
  have := H.edge9_11
  have := H.edge1_12
  omega

private theorem clash57 (v5_7 : a 5 7 = 1) (v5_8 : a 5 8 = 1) (v5_9 : a 5 9 = 1) : False := by
  have := H.row5_7
  omega

private theorem clash58 (v1_9 : a 1 9 = 0) (v2_9 : a 2 9 = 0) (v3_9 : a 3 9 = 0) (v5_9 : a 5 9 = 0) : False := by
  have := H.row9_1
  have := bounds H.bin4_9
  have := bounds H.bin6_9
  omega

private theorem clash59 (v2_9 : a 2 9 = 1) (v4_9 : a 4 9 = 1) : False := by
  have := H.cap9
  have := H.edge9_11
  have := H.edge2_11
  have := H.edge4_11
  omega

private theorem clash60 (v3_9 : a 3 9 = 1) (v6_9 : a 6 9 = 1) (v4_9 : a 4 9 = 1) : False := by
  have := H.cap0
  have := H.edge3_4
  have := H.edge4_6
  have := H.edge4_11
  have := H.edge9_11
  omega

private theorem clash61 (v4_8 : a 4 8 = 1) (v4_9 : a 4 9 = 1) : False := by
  have := H.row4_7
  have := bounds H.bin4_7
  omega

private theorem clash62 (v2_4 : a 2 4 = 1) (v4_8 : a 4 8 = 1) (v2_5 : a 2 5 = 1) (v5_8 : a 5 8 = 1) (v2_8 : a 2 8 = 1) : False := by
  have := H.cap5
  have := bounds H.bin2_7
  have := H.edge7_8
  have := H.edge2_10
  have := H.edge8_10
  have := H.edge2_13
  have := bounds H.bin8_13
  omega

private theorem clash63 (v4_7 : a 4 7 = 0) (v4_8 : a 4 8 = 0) (v4_9 : a 4 9 = 0) : False := by
  have := H.row4_7
  omega

private theorem clash64 (v2_7 : a 2 7 = 0) (v2_8 : a 2 8 = 0) (v2_9 : a 2 9 = 0) : False := by
  have := H.row2_7
  omega

private theorem clash65 (v1_9 : a 1 9 = 1) (v2_9 : a 2 9 = 1) : False := by
  have := H.cap33
  have := H.edge9_11
  have := H.edge1_11
  have := H.edge2_11
  omega

private theorem clash66 (v1_7 : a 1 7 = 0) (v1_8 : a 1 8 = 0) (v1_9 : a 1 9 = 0) : False := by
  have := H.row1_7
  omega

private theorem clash67 (v1_9 : a 1 9 = 0) (v2_9 : a 2 9 = 0) (v5_9 : a 5 9 = 0) (v6_9 : a 6 9 = 0) : False := by
  have := H.row9_1
  have := bounds H.bin3_9
  have := bounds H.bin4_9
  omega

private theorem clash68 (v2_5 : a 2 5 = 1) (v2_9 : a 2 9 = 1) (v3_9 : a 3 9 = 1) (v5_7 : a 5 7 = 1) (v9_12 : a 9 12 = 1) (v5_14 : a 5 14 = 1) (v9_14 : a 9 14 = 1) : False := by
  have := H.cap44
  have := bounds H.bin5_9
  have := H.edge3_5
  have := H.edge7_9
  have := H.edge5_12
  omega

private theorem clash69 (v1_14 : a 1 14 = 0) (v2_14 : a 2 14 = 0) (v3_14 : a 3 14 = 0) (v4_14 : a 4 14 = 0) (v5_14 : a 5 14 = 0) (v6_14 : a 6 14 = 0) (v7_14 : a 7 14 = 0) : False := by
  have := H.row14_1
  have := H.edge8_14
  have := bounds H.bin9_14
  omega

private theorem clash70 (v1_14 : a 1 14 = 0) (v2_14 : a 2 14 = 0) (v3_14 : a 3 14 = 0) (v4_14 : a 4 14 = 0) (v6_14 : a 6 14 = 0) (v7_14 : a 7 14 = 0) (v9_14 : a 9 14 = 0) : False := by
  have := H.row14_1
  have := bounds H.bin5_14
  have := H.edge8_14
  omega

private theorem clash71 (v1_14 : a 1 14 = 0) (v2_14 : a 2 14 = 0) (v3_14 : a 3 14 = 0) (v5_14 : a 5 14 = 0) (v6_14 : a 6 14 = 0) (v7_14 : a 7 14 = 0) (v9_14 : a 9 14 = 0) : False := by
  have := H.row14_1
  have := bounds H.bin4_14
  have := H.edge8_14
  omega

private theorem clash72 (v2_4 : a 2 4 = 1) (v2_9 : a 2 9 = 1) (v3_9 : a 3 9 = 1) (v6_9 : a 6 9 = 1) (v4_14 : a 4 14 = 1) (v9_14 : a 9 14 = 1) : False := by
  have := H.cap48
  have := bounds H.bin4_9
  have := H.edge3_4
  have := H.edge4_6
  have := H.edge4_11
  have := H.edge9_11
  omega

private theorem clash73 (v2_4 : a 2 4 = 1) (v2_5 : a 2 5 = 1) (v4_8 : a 4 8 = 1) (v5_8 : a 5 8 = 1) (v4_14 : a 4 14 = 1) (v5_14 : a 5 14 = 1) : False := by
  have := H.cap15
  have := bounds H.bin4_5
  have := H.edge0_4
  have := H.edge0_5
  have := H.edge3_4
  have := H.edge3_5
  omega

private theorem clash74 (v1_8 : a 1 8 = 1) (v4_8 : a 4 8 = 1) (v5_8 : a 5 8 = 1) (v3_14 : a 3 14 = 1) : False := by
  have := H.cap47
  have := bounds H.bin3_8
  have := H.edge1_3
  have := H.edge3_4
  have := H.edge3_5
  have := H.edge3_10
  have := H.edge8_10
  have := H.edge8_14
  omega

private theorem clash75 (v2_4 : a 2 4 = 1) (v4_8 : a 4 8 = 1) (v2_5 : a 2 5 = 1) (v5_8 : a 5 8 = 1) (v8_13 : a 8 13 = 1) (v2_14 : a 2 14 = 1) : False := by
  have := H.cap46
  have := bounds H.bin2_8
  have := H.edge2_10
  have := H.edge8_10
  have := H.edge2_13
  have := H.edge8_14
  omega

private theorem clash76 (v5_7 : a 5 7 = 1) (v5_8 : a 5 8 = 1) (v7_14 : a 7 14 = 1) : False := by
  have := H.cap2
  have := H.edge7_8
  have := H.edge8_14
  omega

private theorem clash77 (v2_8 : a 2 8 = 0) (v3_8 : a 3 8 = 0) (v5_8 : a 5 8 = 0) (v6_8 : a 6 8 = 0) : False := by
  have := H.row8_1
  have := bounds H.bin1_8
  have := bounds H.bin4_8
  omega

private theorem clash78 (v1_6 : a 1 6 = 1) (v1_8 : a 1 8 = 1) (v4_8 : a 4 8 = 1) (v6_7 : a 6 7 = 1) (v8_13 : a 8 13 = 1) (v6_14 : a 6 14 = 1) : False := by
  have := H.cap45
  have := bounds H.bin6_8
  have := H.edge4_6
  have := H.edge7_8
  have := H.edge6_13
  have := H.edge8_14
  omega

private theorem clash79 (v8_13 : a 8 13 = 1) (v1_14 : a 1 14 = 1) (v1_8 : a 1 8 = 1) : False := by
  have := H.cap41
  have := H.edge1_10
  have := H.edge8_10
  have := H.edge1_13
  have := H.edge8_14
  omega

private theorem clash80 (v2_4 : a 2 4 = 1) (v4_8 : a 4 8 = 1) (v2_5 : a 2 5 = 1) (v8_13 : a 8 13 = 1) (v2_8 : a 2 8 = 1) : False := by
  have := H.cap5
  have := bounds H.bin5_8
  have := bounds H.bin2_7
  have := H.edge7_8
  have := H.edge2_10
  have := H.edge8_10
  have := H.edge2_13
  omega

private theorem clash81 (v1_6 : a 1 6 = 1) (v1_8 : a 1 8 = 1) (v4_8 : a 4 8 = 1) (v6_7 : a 6 7 = 1) (v6_8 : a 6 8 = 1) : False := by
  have := H.cap45
  have := H.edge4_6
  have := H.edge7_8
  have := H.edge6_13
  have := bounds H.bin8_13
  have := bounds H.bin6_14
  have := H.edge8_14
  omega

private theorem clash82 (v3_7 : a 3 7 = 0) (v3_8 : a 3 8 = 0) (v3_9 : a 3 9 = 0) : False := by
  have := H.row3_7
  omega

private theorem clash83 (v1_8 : a 1 8 = 1) (v1_9 : a 1 9 = 1) : False := by
  have := H.row1_7
  have := bounds H.bin1_7
  omega

private theorem clash84 (v1_7 : a 1 7 = 1) (v5_7 : a 5 7 = 1) (v6_7 : a 6 7 = 1) : False := by
  have := H.row7_1
  have := bounds H.bin2_7
  have := bounds H.bin3_7
  have := bounds H.bin4_7
  omega

private theorem clash85 (v2_7 : a 2 7 = 1) (v5_7 : a 5 7 = 1) (v6_7 : a 6 7 = 1) : False := by
  have := H.row7_1
  have := bounds H.bin1_7
  have := bounds H.bin3_7
  have := bounds H.bin4_7
  omega

private theorem clash86 (v3_7 : a 3 7 = 1) (v5_7 : a 5 7 = 1) (v6_7 : a 6 7 = 1) : False := by
  have := H.row7_1
  have := bounds H.bin1_7
  have := bounds H.bin2_7
  have := bounds H.bin4_7
  omega

private theorem clash87 (v4_7 : a 4 7 = 1) (v5_7 : a 5 7 = 1) (v6_7 : a 6 7 = 1) : False := by
  have := H.row7_1
  have := bounds H.bin1_7
  have := bounds H.bin2_7
  have := bounds H.bin3_7
  omega

private theorem clash88 (v2_5 : a 2 5 = 1) (v5_7 : a 5 7 = 1) (v7_12 : a 7 12 = 1) : False := by
  have := H.cap8
  have := H.edge5_12
  have := H.edge0_5
  have := H.edge0_12
  have := H.edge2_12
  omega

private theorem clash89 (v1_5 : a 1 5 = 0) (v2_5 : a 2 5 = 0) : False := by
  have := H.row5_1
  omega

private theorem clash90 (v1_4 : a 1 4 = 0) (v1_5 : a 1 5 = 0) (v1_6 : a 1 6 = 0) : False := by
  have := H.row1_3
  have := H.edge1_3
  omega

private theorem clash91 (v2_7 : a 2 7 = 1) (v3_7 : a 3 7 = 1) (v5_7 : a 5 7 = 1) : False := by
  have := H.row7_1
  have := bounds H.bin1_7
  have := bounds H.bin4_7
  have := bounds H.bin6_7
  omega

private theorem clash92 (v1_8 : a 1 8 = 1) (v5_8 : a 5 8 = 1) (v1_5 : a 1 5 = 1) : False := by
  have := H.cap28
  have := H.edge1_3
  have := H.edge3_5
  have := H.edge1_12
  have := H.edge5_12
  omega

private theorem clash93 (v2_6 : a 2 6 = 1) (v2_7 : a 2 7 = 1) (v4_7 : a 4 7 = 1) (v6_8 : a 6 8 = 1) (v6_9 : a 6 9 = 1) (v7_13 : a 7 13 = 1) : False := by
  have := H.cap14
  have := bounds H.bin6_7
  have := H.edge4_6
  have := H.edge7_8
  have := H.edge7_9
  have := H.edge6_13
  omega

private theorem clash94 (v2_4 : a 2 4 = 1) (v2_9 : a 2 9 = 1) (v6_9 : a 6 9 = 1) (v2_6 : a 2 6 = 1) : False := by
  have := H.cap29
  have := H.edge4_6
  have := H.edge2_13
  have := H.edge6_13
  omega

private theorem clash95 (v2_4 : a 2 4 = 1) (v2_6 : a 2 6 = 1) (v4_8 : a 4 8 = 1) (v6_8 : a 6 8 = 1) : False := by
  have := H.cap27
  have := H.edge4_6
  have := H.edge0_4
  have := H.edge0_6
  omega

private theorem clash96 (v2_4 : a 2 4 = 1) (v2_8 : a 2 8 = 1) (v6_8 : a 6 8 = 1) (v2_6 : a 2 6 = 1) : False := by
  have := H.cap25
  have := H.edge4_6
  have := H.edge2_13
  have := H.edge6_13
  omega

private theorem clash97 (v2_6 : a 2 6 = 1) (v6_8 : a 6 8 = 1) (v8_13 : a 8 13 = 1) : False := by
  have := H.cap22
  have := H.edge6_13
  have := H.edge0_6
  have := H.edge0_13
  have := H.edge2_13
  omega

private theorem clash98 (v2_6 : a 2 6 = 1) (v6_9 : a 6 9 = 1) (v9_13 : a 9 13 = 1) : False := by
  have := H.cap1
  have := H.edge6_13
  have := H.edge0_6
  have := H.edge0_13
  have := H.edge2_13
  omega

private theorem clash99 (v1_8 : a 1 8 = 0) (v2_8 : a 2 8 = 0) (v5_8 : a 5 8 = 0) (v6_8 : a 6 8 = 0) : False := by
  have := H.row8_1
  have := bounds H.bin3_8
  have := bounds H.bin4_8
  omega

private theorem clash100 (v1_5 : a 1 5 = 1) (v3_9 : a 3 9 = 1) (v5_9 : a 5 9 = 1) : False := by
  have := H.cap26
  have := H.edge3_5
  have := H.edge0_3
  have := H.edge0_5
  have := H.edge1_3
  omega

private theorem clash101 (v2_4 : a 2 4 = 1) (v4_8 : a 4 8 = 1) (v5_8 : a 5 8 = 1) (v8_13 : a 8 13 = 1) (v2_8 : a 2 8 = 1) : False := by
  have := H.cap5
  have := bounds H.bin2_5
  have := bounds H.bin2_7
  have := H.edge7_8
  have := H.edge2_10
  have := H.edge8_10
  have := H.edge2_13
  omega

private theorem clash102 (v1_8 : a 1 8 = 0) (v3_8 : a 3 8 = 0) (v4_8 : a 4 8 = 0) (v6_8 : a 6 8 = 0) : False := by
  have := H.row8_1
  have := bounds H.bin2_8
  have := bounds H.bin5_8
  omega

private theorem clash103 (v2_7 : a 2 7 = 1) (v3_7 : a 3 7 = 1) (v6_7 : a 6 7 = 1) : False := by
  have := H.row7_1
  have := bounds H.bin1_7
  have := bounds H.bin4_7
  have := bounds H.bin5_7
  omega

private theorem clash104 (v2_7 : a 2 7 = 1) (v4_7 : a 4 7 = 1) (v6_7 : a 6 7 = 1) : False := by
  have := H.row7_1
  have := bounds H.bin1_7
  have := bounds H.bin3_7
  have := bounds H.bin5_7
  omega

private theorem clash105 (v1_7 : a 1 7 = 1) (v2_7 : a 2 7 = 1) (v6_7 : a 6 7 = 1) : False := by
  have := H.row7_1
  have := bounds H.bin3_7
  have := bounds H.bin4_7
  have := bounds H.bin5_7
  omega

private theorem clash106 (v1_7 : a 1 7 = 1) (v3_7 : a 3 7 = 1) (v6_7 : a 6 7 = 1) : False := by
  have := H.row7_1
  have := bounds H.bin2_7
  have := bounds H.bin4_7
  have := bounds H.bin5_7
  omega

private theorem clash107 (v1_7 : a 1 7 = 1) (v4_7 : a 4 7 = 1) (v6_7 : a 6 7 = 1) : False := by
  have := H.row7_1
  have := bounds H.bin2_7
  have := bounds H.bin3_7
  have := bounds H.bin5_7
  omega

private theorem clash108 (v2_6 : a 2 6 = 1) (v6_7 : a 6 7 = 1) (v7_13 : a 7 13 = 1) : False := by
  have := H.cap3
  have := H.edge6_13
  have := H.edge0_6
  have := H.edge0_13
  have := H.edge2_13
  omega

private theorem clash109 (v1_6 : a 1 6 = 0) (v2_6 : a 2 6 = 0) : False := by
  have := H.row6_1
  omega

private theorem clash110 (v1_5 : a 1 5 = 1) (v1_6 : a 1 6 = 1) : False := by
  have := H.row1_3
  have := H.edge1_3
  have := bounds H.bin1_4
  omega

private theorem clash111 (v1_4 : a 1 4 = 0) (v2_4 : a 2 4 = 0) : False := by
  have := H.row4_1
  omega

private theorem clash112 (v1_8 : a 1 8 = 1) (v4_8 : a 4 8 = 1) (v5_8 : a 5 8 = 1) (v6_8 : a 6 8 = 1) : False := by
  have := H.row8_1
  have := bounds H.bin2_8
  have := bounds H.bin3_8
  omega

private theorem clash113 (v2_5 : a 2 5 = 1) (v5_8 : a 5 8 = 1) (v2_6 : a 2 6 = 1) (v6_8 : a 6 8 = 1) (v2_8 : a 2 8 = 1) : False := by
  have := H.cap20
  have := bounds H.bin2_7
  have := H.edge7_8
  have := H.edge2_10
  have := H.edge8_10
  have := H.edge2_13
  have := bounds H.bin8_13
  omega

private theorem clash114 (v2_9 : a 2 9 = 0) (v3_9 : a 3 9 = 0) (v4_9 : a 4 9 = 0) (v5_9 : a 5 9 = 0) : False := by
  have := H.row9_1
  have := bounds H.bin1_9
  have := bounds H.bin6_9
  omega

private theorem clash115 (v3_9 : a 3 9 = 1) (v6_9 : a 6 9 = 1) (v9_12 : a 9 12 = 1) (v1_9 : a 1 9 = 1) : False := by
  have := H.cap39
  have := H.edge1_3
  have := bounds H.bin1_6
  have := bounds H.bin1_7
  have := H.edge7_9
  have := H.edge1_11
  have := H.edge9_11
  have := H.edge1_12
  omega

private theorem clash116 (v2_5 : a 2 5 = 1) (v2_6 : a 2 6 = 1) (v6_9 : a 6 9 = 1) (v9_12 : a 9 12 = 1) (v2_9 : a 2 9 = 1) : False := by
  have := H.cap12
  have := bounds H.bin5_9
  have := bounds H.bin2_7
  have := H.edge7_9
  have := H.edge2_11
  have := H.edge9_11
  have := H.edge2_12
  omega

private theorem clash117 (v2_5 : a 2 5 = 1) (v5_8 : a 5 8 = 1) (v2_6 : a 2 6 = 1) (v8_13 : a 8 13 = 1) (v2_8 : a 2 8 = 1) : False := by
  have := H.cap20
  have := bounds H.bin6_8
  have := bounds H.bin2_7
  have := H.edge7_8
  have := H.edge2_10
  have := H.edge8_10
  have := H.edge2_13
  omega

private theorem clash118 (v2_5 : a 2 5 = 1) (v5_8 : a 5 8 = 1) (v2_6 : a 2 6 = 1) (v6_8 : a 6 8 = 1) (v2_7 : a 2 7 = 1) (v8_13 : a 8 13 = 1) : False := by
  have := H.cap20
  have := bounds H.bin2_8
  have := H.edge7_8
  have := H.edge2_10
  have := H.edge8_10
  have := H.edge2_13
  omega

private theorem clash119 (v1_8 : a 1 8 = 1) (v4_8 : a 4 8 = 1) (v1_4 : a 1 4 = 1) : False := by
  have := H.cap40
  have := H.edge1_3
  have := H.edge3_4
  have := H.edge1_11
  have := H.edge4_11
  omega

private theorem clash120 (v1_9 : a 1 9 = 1) (v3_9 : a 3 9 = 1) (v5_9 : a 5 9 = 1) (v6_9 : a 6 9 = 1) : False := by
  have := H.row9_1
  have := bounds H.bin2_9
  have := bounds H.bin4_9
  omega

private theorem clash121 (v3_9 : a 3 9 = 1) (v4_9 : a 4 9 = 1) (v5_9 : a 5 9 = 1) (v6_9 : a 6 9 = 1) : False := by
  have := H.row9_1
  have := bounds H.bin1_9
  have := bounds H.bin2_9
  omega

private theorem clash122 (v3_8 : a 3 8 = 1) (v3_9 : a 3 9 = 1) : False := by
  have := H.row3_7
  have := bounds H.bin3_7
  omega

private theorem clash123 (v2_7 : a 2 7 = 1) (v2_8 : a 2 8 = 1) : False := by
  have := H.row2_7
  have := bounds H.bin2_9
  omega

private theorem clash124 (v1_8 : a 1 8 = 0) (v3_8 : a 3 8 = 0) (v5_8 : a 5 8 = 0) (v6_8 : a 6 8 = 0) : False := by
  have := H.row8_1
  have := bounds H.bin2_8
  have := bounds H.bin4_8
  omega

private theorem clash125 (v3_8 : a 3 8 = 0) (v4_8 : a 4 8 = 0) (v5_8 : a 5 8 = 0) (v6_8 : a 6 8 = 0) : False := by
  have := H.row8_1
  have := bounds H.bin1_8
  have := bounds H.bin2_8
  omega

private theorem clash126 (v2_6 : a 2 6 = 1) (v6_8 : a 6 8 = 1) (v8_12 : a 8 12 = 1) (v2_8 : a 2 8 = 1) : False := by
  have := H.cap10
  have := H.edge2_10
  have := H.edge8_10
  have := H.edge2_12
  omega

private theorem clash127 (v2_8 : a 2 8 = 0) (v3_8 : a 3 8 = 0) (v4_8 : a 4 8 = 0) (v5_8 : a 5 8 = 0) : False := by
  have := H.row8_1
  have := bounds H.bin1_8
  have := bounds H.bin6_8
  omega

private theorem clash128 (v2_5 : a 2 5 = 1) (v5_9 : a 5 9 = 1) (v2_6 : a 2 6 = 1) (v6_9 : a 6 9 = 1) (v2_9 : a 2 9 = 1) : False := by
  have := H.cap12
  have := bounds H.bin2_7
  have := H.edge7_9
  have := H.edge2_11
  have := H.edge9_11
  have := H.edge2_12
  have := bounds H.bin9_12
  omega

private theorem clash129 (v1_4 : a 1 4 = 1) (v1_5 : a 1 5 = 1) : False := by
  have := H.row1_3
  have := H.edge1_3
  have := bounds H.bin1_6
  omega

private theorem clash130 (v1_4 : a 1 4 = 1) (v1_6 : a 1 6 = 1) : False := by
  have := H.row1_3
  have := H.edge1_3
  have := bounds H.bin1_5
  omega

set_option maxHeartbeats 2000000 in
theorem obstruct : False := by
  rcases H.bin1_4 with v1_4|v1_4
  · have v2_4 := H.bin2_4.resolve_left (fun v2_4 => clash111 H v1_4 v2_4)
    rcases H.bin1_5 with v1_5|v1_5
    · have v1_6 := H.bin1_6.resolve_left (fun v1_6 => clash90 H v1_4 v1_5 v1_6)
      have v2_5 := H.bin2_5.resolve_left (fun v2_5 => clash89 H v1_5 v2_5)
      rcases H.bin5_7 with v5_7|v5_7
      · have v5_9 := H.bin5_9.resolve_left (fun v5_9 => clash40 H v5_7 v5_9)
        have v5_8 := H.bin5_8.resolve_left (fun v5_8 => clash39 H v5_7 v5_8)
        have v9_12 := H.bin9_12.resolve_right (fun v9_12 => clash38 H v2_5 v5_9 v9_12)
        have v8_12 := H.bin8_12.resolve_right (fun v8_12 => clash37 H v2_5 v5_8 v8_12)
        have v7_12 := H.bin7_12.resolve_left (fun v7_12 => clash36 H v7_12 v8_12 v9_12)
        rcases H.bin6_9 with v6_9|v6_9
        · have v6_8 := H.bin6_8.resolve_left (fun v6_8 => clash11 H v6_8 v6_9)
          have v6_7 := H.bin6_7.resolve_left (fun v6_7 => clash10 H v6_7 v6_9)
          have v8_13 := H.bin8_13.resolve_right (fun v8_13 => clash9 H v1_6 v6_8 v8_13)
          have v7_13 := H.bin7_13.resolve_right (fun v7_13 => clash8 H v1_6 v6_7 v7_13)
          have v9_13 := H.bin9_13.resolve_left (fun v9_13 => clash7 H v7_13 v8_13 v9_13)
          have v2_9 := H.bin2_9.resolve_right (fun v2_9 => clash6 H v2_5 v5_9 v9_13 v2_9)
          rcases H.bin1_9 with v1_9|v1_9
          · have v4_9 := H.bin4_9.resolve_left (fun v4_9 => clash2 H v1_9 v2_9 v4_9 v6_9)
            have v3_9 := H.bin3_9.resolve_left (fun v3_9 => clash1 H v1_9 v2_9 v3_9 v6_9)
            exact clash0 H v3_9 v4_9 v5_9 v9_13
          · have v3_9 := H.bin3_9.resolve_right (fun v3_9 => clash5 H v3_9 v9_13 v1_9)
            have v4_9 := H.bin4_9.resolve_right (fun v4_9 => clash4 H v1_9 v4_9)
            exact clash3 H v2_9 v3_9 v4_9 v6_9
        · have v9_13 := H.bin9_13.resolve_right (fun v9_13 => clash35 H v1_6 v6_9 v9_13)
          rcases H.bin6_7 with v6_7|v6_7
          · have v6_8 := H.bin6_8.resolve_left (fun v6_8 => clash22 H v6_7 v6_8)
            have v8_13 := H.bin8_13.resolve_right (fun v8_13 => clash9 H v1_6 v6_8 v8_13)
            have v7_13 := H.bin7_13.resolve_left (fun v7_13 => clash7 H v7_13 v8_13 v9_13)
            rcases H.bin1_7 with v1_7|v1_7
            · rcases H.bin2_7 with v2_7|v2_7
              · have v4_7 := H.bin4_7.resolve_left (fun v4_7 => clash14 H v1_7 v2_7 v4_7 v5_7 v6_7)
                have v3_7 := H.bin3_7.resolve_left (fun v3_7 => clash13 H v1_7 v2_7 v3_7 v5_7 v6_7)
                exact clash12 H v3_7 v4_7 v7_12 v7_13
              · have v4_7 := H.bin4_7.resolve_right (fun v4_7 => clash17 H v2_4 v4_7 v7_12 v7_13 v2_7)
                have v3_7 := H.bin3_7.resolve_right (fun v3_7 => clash16 H v2_5 v2_7 v3_7 v5_8 v5_9 v7_12)
                exact clash15 H v1_7 v3_7 v4_7 v5_7 v6_7
            · have v2_7 := H.bin2_7.resolve_right (fun v2_7 => clash21 H v1_7 v2_7)
              have v4_7 := H.bin4_7.resolve_right (fun v4_7 => clash20 H v1_6 v1_7 v4_7 v6_8 v6_9 v7_13)
              have v3_7 := H.bin3_7.resolve_right (fun v3_7 => clash19 H v3_7 v7_12 v7_13 v1_7)
              exact clash18 H v2_7 v3_7 v4_7 v5_7 v6_7
          · have v6_8 := H.bin6_8.resolve_right (fun v6_8 => clash34 H v6_7 v6_8 v6_9)
            have v7_13 := H.bin7_13.resolve_right (fun v7_13 => clash8 H v1_6 v6_7 v7_13)
            have v8_13 := H.bin8_13.resolve_left (fun v8_13 => clash7 H v7_13 v8_13 v9_13)
            have v2_8 := H.bin2_8.resolve_right (fun v2_8 => clash33 H v2_4 v2_5 v5_8 v8_13 v2_8)
            rcases H.bin1_8 with v1_8|v1_8
            · have v4_8 := H.bin4_8.resolve_left (fun v4_8 => clash25 H v1_8 v2_8 v4_8 v6_8)
              have v3_8 := H.bin3_8.resolve_left (fun v3_8 => clash24 H v1_8 v2_8 v3_8 v6_8)
              exact clash23 H v4_8 v5_8 v3_8
            · have v1_7 := H.bin1_7.resolve_right (fun v1_7 => clash32 H v1_7 v1_8)
              have v3_8 := H.bin3_8.resolve_right (fun v3_8 => clash31 H v1_8 v3_8)
              have v4_8 := H.bin4_8.resolve_left (fun v4_8 => clash30 H v2_8 v3_8 v4_8 v6_8)
              have v2_7 := H.bin2_7.resolve_right (fun v2_7 => clash29 H v2_4 v4_8 v2_5 v5_8 v2_7 v8_13)
              have v3_7 := H.bin3_7.resolve_right (fun v3_7 => clash28 H v1_8 v4_8 v5_8 v3_7)
              have v4_7 := H.bin4_7.resolve_right (fun v4_7 => clash27 H v4_7 v4_8)
              exact clash26 H v1_7 v2_7 v3_7 v4_7 v5_7
      · have v7_12 := H.bin7_12.resolve_right (fun v7_12 => clash88 H v2_5 v5_7 v7_12)
        rcases H.bin6_7 with v6_7|v6_7
        · have v6_9 := H.bin6_9.resolve_left (fun v6_9 => clash10 H v6_7 v6_9)
          have v6_8 := H.bin6_8.resolve_left (fun v6_8 => clash22 H v6_7 v6_8)
          rcases H.bin4_9 with v4_9|v4_9
          · rcases H.bin5_8 with v5_8|v5_8
            · have v5_9 := H.bin5_9.resolve_left (fun v5_9 => clash48 H v5_8 v5_9)
              have v9_12 := H.bin9_12.resolve_right (fun v9_12 => clash38 H v2_5 v5_9 v9_12)
              have v8_12 := H.bin8_12.resolve_left (fun v8_12 => clash36 H v7_12 v8_12 v9_12)
              have v1_8 := H.bin1_8.resolve_right (fun v1_8 => clash47 H v1_6 v6_8 v8_12 v1_8)
              rcases H.bin2_8 with v2_8|v2_8
              · have v4_8 := H.bin4_8.resolve_left (fun v4_8 => clash43 H v1_8 v2_8 v4_8 v5_8)
                have v3_8 := H.bin3_8.resolve_left (fun v3_8 => clash42 H v1_8 v2_8 v3_8 v5_8)
                exact clash41 H v3_8 v4_8 v6_8 v8_12
              · have v3_8 := H.bin3_8.resolve_right (fun v3_8 => clash46 H v2_8 v3_8)
                have v4_8 := H.bin4_8.resolve_right (fun v4_8 => clash45 H v2_4 v4_8 v8_12 v2_8)
                exact clash44 H v1_8 v3_8 v4_8 v5_8
            · have v5_9 := H.bin5_9.resolve_right (fun v5_9 => clash57 H v5_7 v5_8 v5_9)
              have v8_12 := H.bin8_12.resolve_right (fun v8_12 => clash37 H v2_5 v5_8 v8_12)
              have v9_12 := H.bin9_12.resolve_left (fun v9_12 => clash36 H v7_12 v8_12 v9_12)
              have v1_9 := H.bin1_9.resolve_right (fun v1_9 => clash56 H v1_6 v6_9 v9_12 v1_9)
              have v3_9 := H.bin3_9.resolve_left (fun v3_9 => clash55 H v1_9 v3_9 v4_9 v5_9)
              have v2_9 := H.bin2_9.resolve_left (fun v2_9 => clash54 H v1_9 v2_9 v4_9 v5_9)
              have v2_7 := H.bin2_7.resolve_right (fun v2_7 => clash53 H v2_5 v6_9 v2_7 v9_12 v2_9)
              have v4_7 := H.bin4_7.resolve_right (fun v4_7 => clash52 H v2_4 v2_9 v3_9 v6_9 v4_7)
              have v1_7 := H.bin1_7.resolve_right (fun v1_7 => clash51 H v3_9 v1_6 v6_9 v1_7 v9_12)
              have v3_7 := H.bin3_7.resolve_right (fun v3_7 => clash50 H v3_7 v3_9)
              exact clash49 H v1_7 v2_7 v3_7 v4_7 v6_7
          · have v4_8 := H.bin4_8.resolve_right (fun v4_8 => clash61 H v4_8 v4_9)
            have v3_9 := H.bin3_9.resolve_right (fun v3_9 => clash60 H v3_9 v6_9 v4_9)
            have v2_9 := H.bin2_9.resolve_right (fun v2_9 => clash59 H v2_9 v4_9)
            have v1_9 := H.bin1_9.resolve_right (fun v1_9 => clash4 H v1_9 v4_9)
            have v5_9 := H.bin5_9.resolve_left (fun v5_9 => clash58 H v1_9 v2_9 v3_9 v5_9)
            have v9_12 := H.bin9_12.resolve_right (fun v9_12 => clash38 H v2_5 v5_9 v9_12)
            have v5_8 := H.bin5_8.resolve_right (fun v5_8 => clash57 H v5_7 v5_8 v5_9)
            have v8_12 := H.bin8_12.resolve_left (fun v8_12 => clash36 H v7_12 v8_12 v9_12)
            have v1_8 := H.bin1_8.resolve_right (fun v1_8 => clash47 H v1_6 v6_8 v8_12 v1_8)
            have v3_8 := H.bin3_8.resolve_left (fun v3_8 => clash44 H v1_8 v3_8 v4_8 v5_8)
            have v2_8 := H.bin2_8.resolve_left (fun v2_8 => clash43 H v1_8 v2_8 v4_8 v5_8)
            exact clash46 H v2_8 v3_8
        · have v4_7 := H.bin4_7.resolve_right (fun v4_7 => clash87 H v4_7 v5_7 v6_7)
          have v3_7 := H.bin3_7.resolve_right (fun v3_7 => clash86 H v3_7 v5_7 v6_7)
          have v2_7 := H.bin2_7.resolve_right (fun v2_7 => clash85 H v2_7 v5_7 v6_7)
          have v1_7 := H.bin1_7.resolve_right (fun v1_7 => clash84 H v1_7 v5_7 v6_7)
          have v7_13 := H.bin7_13.resolve_right (fun v7_13 => clash8 H v1_6 v6_7 v7_13)
          rcases H.bin1_8 with v1_8|v1_8
          · have v1_9 := H.bin1_9.resolve_left (fun v1_9 => clash66 H v1_7 v1_8 v1_9)
            have v2_9 := H.bin2_9.resolve_right (fun v2_9 => clash65 H v1_9 v2_9)
            have v4_9 := H.bin4_9.resolve_right (fun v4_9 => clash4 H v1_9 v4_9)
            have v2_8 := H.bin2_8.resolve_left (fun v2_8 => clash64 H v2_7 v2_8 v2_9)
            have v4_8 := H.bin4_8.resolve_left (fun v4_8 => clash63 H v4_7 v4_8 v4_9)
            have v5_8 := H.bin5_8.resolve_right (fun v5_8 => clash62 H v2_4 v4_8 v2_5 v5_8 v2_8)
            have v8_12 := H.bin8_12.resolve_right (fun v8_12 => clash45 H v2_4 v4_8 v8_12 v2_8)
            have v5_9 := H.bin5_9.resolve_left (fun v5_9 => clash48 H v5_8 v5_9)
            have v9_12 := H.bin9_12.resolve_left (fun v9_12 => clash36 H v7_12 v8_12 v9_12)
            exact clash38 H v2_5 v5_9 v9_12
          · have v1_9 := H.bin1_9.resolve_right (fun v1_9 => clash83 H v1_8 v1_9)
            have v3_8 := H.bin3_8.resolve_right (fun v3_8 => clash31 H v1_8 v3_8)
            have v3_9 := H.bin3_9.resolve_left (fun v3_9 => clash82 H v3_7 v3_8 v3_9)
            rcases H.bin4_8 with v4_8|v4_8
            · have v4_9 := H.bin4_9.resolve_left (fun v4_9 => clash63 H v4_7 v4_8 v4_9)
              have v6_9 := H.bin6_9.resolve_right (fun v6_9 => clash60 H v3_9 v6_9 v4_9)
              have v2_9 := H.bin2_9.resolve_right (fun v2_9 => clash59 H v2_9 v4_9)
              have v6_8 := H.bin6_8.resolve_left (fun v6_8 => clash11 H v6_8 v6_9)
              have v5_9 := H.bin5_9.resolve_left (fun v5_9 => clash67 H v1_9 v2_9 v5_9 v6_9)
              have v9_12 := H.bin9_12.resolve_right (fun v9_12 => clash38 H v2_5 v5_9 v9_12)
              have v8_12 := H.bin8_12.resolve_right (fun v8_12 => clash47 H v1_6 v6_8 v8_12 v1_8)
              exact clash36 H v7_12 v8_12 v9_12
            · have v6_8 := H.bin6_8.resolve_right (fun v6_8 => clash81 H v1_6 v1_8 v4_8 v6_7 v6_8)
              have v6_9 := H.bin6_9.resolve_left (fun v6_9 => clash11 H v6_8 v6_9)
              have v9_13 := H.bin9_13.resolve_right (fun v9_13 => clash35 H v1_6 v6_9 v9_13)
              have v8_13 := H.bin8_13.resolve_left (fun v8_13 => clash7 H v7_13 v8_13 v9_13)
              have v2_8 := H.bin2_8.resolve_right (fun v2_8 => clash80 H v2_4 v4_8 v2_5 v8_13 v2_8)
              have v1_14 := H.bin1_14.resolve_right (fun v1_14 => clash79 H v8_13 v1_14 v1_8)
              have v6_14 := H.bin6_14.resolve_right (fun v6_14 => clash78 H v1_6 v1_8 v4_8 v6_7 v8_13 v6_14)
              have v2_9 := H.bin2_9.resolve_left (fun v2_9 => clash64 H v2_7 v2_8 v2_9)
              have v5_8 := H.bin5_8.resolve_left (fun v5_8 => clash77 H v2_8 v3_8 v5_8 v6_8)
              have v7_14 := H.bin7_14.resolve_right (fun v7_14 => clash76 H v5_7 v5_8 v7_14)
              have v8_12 := H.bin8_12.resolve_right (fun v8_12 => clash37 H v2_5 v5_8 v8_12)
              have v2_14 := H.bin2_14.resolve_right (fun v2_14 => clash75 H v2_4 v4_8 v2_5 v5_8 v8_13 v2_14)
              have v3_14 := H.bin3_14.resolve_right (fun v3_14 => clash74 H v1_8 v4_8 v5_8 v3_14)
              have v9_12 := H.bin9_12.resolve_left (fun v9_12 => clash36 H v7_12 v8_12 v9_12)
              rcases H.bin4_14 with v4_14|v4_14
              · have v9_14 := H.bin9_14.resolve_left (fun v9_14 => clash70 H v1_14 v2_14 v3_14 v4_14 v6_14 v7_14 v9_14)
                have v5_14 := H.bin5_14.resolve_left (fun v5_14 => clash69 H v1_14 v2_14 v3_14 v4_14 v5_14 v6_14 v7_14)
                exact clash68 H v2_5 v2_9 v3_9 v5_7 v9_12 v5_14 v9_14
              · have v5_14 := H.bin5_14.resolve_right (fun v5_14 => clash73 H v2_4 v2_5 v4_8 v5_8 v4_14 v5_14)
                have v9_14 := H.bin9_14.resolve_right (fun v9_14 => clash72 H v2_4 v2_9 v3_9 v6_9 v4_14 v9_14)
                exact clash71 H v1_14 v2_14 v3_14 v5_14 v6_14 v7_14 v9_14
    · have v1_6 := H.bin1_6.resolve_right (fun v1_6 => clash110 H v1_5 v1_6)
      have v2_6 := H.bin2_6.resolve_left (fun v2_6 => clash109 H v1_6 v2_6)
      rcases H.bin6_7 with v6_7|v6_7
      · have v6_9 := H.bin6_9.resolve_left (fun v6_9 => clash10 H v6_7 v6_9)
        have v6_8 := H.bin6_8.resolve_left (fun v6_8 => clash22 H v6_7 v6_8)
        have v9_13 := H.bin9_13.resolve_right (fun v9_13 => clash98 H v2_6 v6_9 v9_13)
        have v8_13 := H.bin8_13.resolve_right (fun v8_13 => clash97 H v2_6 v6_8 v8_13)
        have v2_8 := H.bin2_8.resolve_right (fun v2_8 => clash96 H v2_4 v2_8 v6_8 v2_6)
        have v4_8 := H.bin4_8.resolve_right (fun v4_8 => clash95 H v2_4 v2_6 v4_8 v6_8)
        have v2_9 := H.bin2_9.resolve_right (fun v2_9 => clash94 H v2_4 v2_9 v6_9 v2_6)
        have v2_7 := H.bin2_7.resolve_left (fun v2_7 => clash64 H v2_7 v2_8 v2_9)
        have v7_13 := H.bin7_13.resolve_left (fun v7_13 => clash7 H v7_13 v8_13 v9_13)
        have v4_7 := H.bin4_7.resolve_right (fun v4_7 => clash93 H v2_6 v2_7 v4_7 v6_8 v6_9 v7_13)
        have v1_7 := H.bin1_7.resolve_right (fun v1_7 => clash21 H v1_7 v2_7)
        have v4_9 := H.bin4_9.resolve_left (fun v4_9 => clash63 H v4_7 v4_8 v4_9)
        have v3_9 := H.bin3_9.resolve_right (fun v3_9 => clash60 H v3_9 v6_9 v4_9)
        have v1_9 := H.bin1_9.resolve_right (fun v1_9 => clash4 H v1_9 v4_9)
        have v1_8 := H.bin1_8.resolve_left (fun v1_8 => clash66 H v1_7 v1_8 v1_9)
        have v3_8 := H.bin3_8.resolve_right (fun v3_8 => clash31 H v1_8 v3_8)
        have v5_8 := H.bin5_8.resolve_right (fun v5_8 => clash92 H v1_8 v5_8 v1_5)
        have v3_7 := H.bin3_7.resolve_left (fun v3_7 => clash82 H v3_7 v3_8 v3_9)
        have v5_7 := H.bin5_7.resolve_left (fun v5_7 => clash39 H v5_7 v5_8)
        exact clash91 H v2_7 v3_7 v5_7
      · have v7_13 := H.bin7_13.resolve_right (fun v7_13 => clash108 H v2_6 v6_7 v7_13)
        rcases H.bin5_8 with v5_8|v5_8
        · have v5_9 := H.bin5_9.resolve_left (fun v5_9 => clash48 H v5_8 v5_9)
          have v5_7 := H.bin5_7.resolve_left (fun v5_7 => clash39 H v5_7 v5_8)
          have v3_7 := H.bin3_7.resolve_right (fun v3_7 => clash86 H v3_7 v5_7 v6_7)
          have v3_9 := H.bin3_9.resolve_right (fun v3_9 => clash100 H v1_5 v3_9 v5_9)
          have v3_8 := H.bin3_8.resolve_left (fun v3_8 => clash82 H v3_7 v3_8 v3_9)
          have v2_8 := H.bin2_8.resolve_right (fun v2_8 => clash46 H v2_8 v3_8)
          have v1_8 := H.bin1_8.resolve_right (fun v1_8 => clash31 H v1_8 v3_8)
          have v6_8 := H.bin6_8.resolve_left (fun v6_8 => clash99 H v1_8 v2_8 v5_8 v6_8)
          have v4_8 := H.bin4_8.resolve_left (fun v4_8 => clash43 H v1_8 v2_8 v4_8 v5_8)
          exact clash95 H v2_4 v2_6 v4_8 v6_8
        · have v1_8 := H.bin1_8.resolve_right (fun v1_8 => clash92 H v1_8 v5_8 v1_5)
          rcases H.bin1_7 with v1_7|v1_7
          · have v1_9 := H.bin1_9.resolve_left (fun v1_9 => clash66 H v1_7 v1_8 v1_9)
            have v2_9 := H.bin2_9.resolve_right (fun v2_9 => clash65 H v1_9 v2_9)
            have v4_9 := H.bin4_9.resolve_right (fun v4_9 => clash4 H v1_9 v4_9)
            rcases H.bin2_7 with v2_7|v2_7
            · have v2_8 := H.bin2_8.resolve_left (fun v2_8 => clash64 H v2_7 v2_8 v2_9)
              have v3_8 := H.bin3_8.resolve_right (fun v3_8 => clash46 H v2_8 v3_8)
              have v6_8 := H.bin6_8.resolve_right (fun v6_8 => clash96 H v2_4 v2_8 v6_8 v2_6)
              have v6_9 := H.bin6_9.resolve_left (fun v6_9 => clash11 H v6_8 v6_9)
              have v4_8 := H.bin4_8.resolve_left (fun v4_8 => clash102 H v1_8 v3_8 v4_8 v6_8)
              have v9_13 := H.bin9_13.resolve_right (fun v9_13 => clash98 H v2_6 v6_9 v9_13)
              have v8_13 := H.bin8_13.resolve_right (fun v8_13 => clash101 H v2_4 v4_8 v5_8 v8_13 v2_8)
              exact clash7 H v7_13 v8_13 v9_13
            · have v5_7 := H.bin5_7.resolve_right (fun v5_7 => clash85 H v2_7 v5_7 v6_7)
              have v4_7 := H.bin4_7.resolve_right (fun v4_7 => clash104 H v2_7 v4_7 v6_7)
              have v3_7 := H.bin3_7.resolve_right (fun v3_7 => clash103 H v2_7 v3_7 v6_7)
              have v4_8 := H.bin4_8.resolve_left (fun v4_8 => clash63 H v4_7 v4_8 v4_9)
              have v5_9 := H.bin5_9.resolve_left (fun v5_9 => clash40 H v5_7 v5_9)
              have v3_9 := H.bin3_9.resolve_right (fun v3_9 => clash100 H v1_5 v3_9 v5_9)
              have v3_8 := H.bin3_8.resolve_right (fun v3_8 => clash23 H v4_8 v5_8 v3_8)
              exact clash82 H v3_7 v3_8 v3_9
          · have v5_7 := H.bin5_7.resolve_right (fun v5_7 => clash84 H v1_7 v5_7 v6_7)
            have v4_7 := H.bin4_7.resolve_right (fun v4_7 => clash107 H v1_7 v4_7 v6_7)
            have v3_7 := H.bin3_7.resolve_right (fun v3_7 => clash106 H v1_7 v3_7 v6_7)
            have v2_7 := H.bin2_7.resolve_right (fun v2_7 => clash105 H v1_7 v2_7 v6_7)
            have v5_9 := H.bin5_9.resolve_left (fun v5_9 => clash40 H v5_7 v5_9)
            have v3_9 := H.bin3_9.resolve_right (fun v3_9 => clash100 H v1_5 v3_9 v5_9)
            have v3_8 := H.bin3_8.resolve_left (fun v3_8 => clash82 H v3_7 v3_8 v3_9)
            have v2_8 := H.bin2_8.resolve_right (fun v2_8 => clash46 H v2_8 v3_8)
            have v4_8 := H.bin4_8.resolve_right (fun v4_8 => clash23 H v4_8 v5_8 v3_8)
            have v2_9 := H.bin2_9.resolve_left (fun v2_9 => clash64 H v2_7 v2_8 v2_9)
            have v4_9 := H.bin4_9.resolve_left (fun v4_9 => clash63 H v4_7 v4_8 v4_9)
            exact clash59 H v2_9 v4_9
  · have v1_6 := H.bin1_6.resolve_right (fun v1_6 => clash130 H v1_4 v1_6)
    have v1_5 := H.bin1_5.resolve_right (fun v1_5 => clash129 H v1_4 v1_5)
    have v2_5 := H.bin2_5.resolve_left (fun v2_5 => clash89 H v1_5 v2_5)
    have v2_6 := H.bin2_6.resolve_left (fun v2_6 => clash109 H v1_6 v2_6)
    rcases H.bin5_9 with v5_9|v5_9
    · have v5_8 := H.bin5_8.resolve_left (fun v5_8 => clash48 H v5_8 v5_9)
      have v5_7 := H.bin5_7.resolve_left (fun v5_7 => clash40 H v5_7 v5_9)
      have v7_12 := H.bin7_12.resolve_right (fun v7_12 => clash88 H v2_5 v5_7 v7_12)
      have v8_12 := H.bin8_12.resolve_right (fun v8_12 => clash37 H v2_5 v5_8 v8_12)
      have v9_12 := H.bin9_12.resolve_left (fun v9_12 => clash36 H v7_12 v8_12 v9_12)
      rcases H.bin6_9 with v6_9|v6_9
      · have v6_8 := H.bin6_8.resolve_left (fun v6_8 => clash11 H v6_8 v6_9)
        have v6_7 := H.bin6_7.resolve_left (fun v6_7 => clash10 H v6_7 v6_9)
        have v4_7 := H.bin4_7.resolve_right (fun v4_7 => clash87 H v4_7 v5_7 v6_7)
        have v2_7 := H.bin2_7.resolve_right (fun v2_7 => clash85 H v2_7 v5_7 v6_7)
        have v1_7 := H.bin1_7.resolve_right (fun v1_7 => clash84 H v1_7 v5_7 v6_7)
        have v2_8 := H.bin2_8.resolve_right (fun v2_8 => clash113 H v2_5 v5_8 v2_6 v6_8 v2_8)
        have v2_9 := H.bin2_9.resolve_left (fun v2_9 => clash64 H v2_7 v2_8 v2_9)
        have v4_9 := H.bin4_9.resolve_right (fun v4_9 => clash59 H v2_9 v4_9)
        have v1_9 := H.bin1_9.resolve_right (fun v1_9 => clash65 H v1_9 v2_9)
        have v1_8 := H.bin1_8.resolve_left (fun v1_8 => clash66 H v1_7 v1_8 v1_9)
        have v4_8 := H.bin4_8.resolve_left (fun v4_8 => clash63 H v4_7 v4_8 v4_9)
        exact clash112 H v1_8 v4_8 v5_8 v6_8
      · have v2_9 := H.bin2_9.resolve_right (fun v2_9 => clash116 H v2_5 v2_6 v6_9 v9_12 v2_9)
        rcases H.bin1_9 with v1_9|v1_9
        · have v4_9 := H.bin4_9.resolve_left (fun v4_9 => clash54 H v1_9 v2_9 v4_9 v5_9)
          have v3_9 := H.bin3_9.resolve_left (fun v3_9 => clash58 H v1_9 v2_9 v3_9 v5_9)
          exact clash60 H v3_9 v6_9 v4_9
        · have v4_9 := H.bin4_9.resolve_right (fun v4_9 => clash4 H v1_9 v4_9)
          have v3_9 := H.bin3_9.resolve_right (fun v3_9 => clash115 H v3_9 v6_9 v9_12 v1_9)
          exact clash114 H v2_9 v3_9 v4_9 v5_9
    · have v9_12 := H.bin9_12.resolve_right (fun v9_12 => clash38 H v2_5 v5_9 v9_12)
      rcases H.bin2_9 with v2_9|v2_9
      · rcases H.bin5_7 with v5_7|v5_7
        · have v5_8 := H.bin5_8.resolve_left (fun v5_8 => clash39 H v5_7 v5_8)
          have v8_12 := H.bin8_12.resolve_right (fun v8_12 => clash37 H v2_5 v5_8 v8_12)
          have v7_12 := H.bin7_12.resolve_left (fun v7_12 => clash36 H v7_12 v8_12 v9_12)
          rcases H.bin2_7 with v2_7|v2_7
          · have v2_8 := H.bin2_8.resolve_left (fun v2_8 => clash64 H v2_7 v2_8 v2_9)
            have v8_13 := H.bin8_13.resolve_right (fun v8_13 => clash117 H v2_5 v5_8 v2_6 v8_13 v2_8)
            have v6_8 := H.bin6_8.resolve_right (fun v6_8 => clash113 H v2_5 v5_8 v2_6 v6_8 v2_8)
            have v6_9 := H.bin6_9.resolve_left (fun v6_9 => clash11 H v6_8 v6_9)
            have v6_7 := H.bin6_7.resolve_left (fun v6_7 => clash22 H v6_7 v6_8)
            have v9_13 := H.bin9_13.resolve_right (fun v9_13 => clash98 H v2_6 v6_9 v9_13)
            have v7_13 := H.bin7_13.resolve_right (fun v7_13 => clash108 H v2_6 v6_7 v7_13)
            exact clash7 H v7_13 v8_13 v9_13
          · have v2_8 := H.bin2_8.resolve_right (fun v2_8 => clash123 H v2_7 v2_8)
            have v3_7 := H.bin3_7.resolve_right (fun v3_7 => clash16 H v2_5 v2_7 v3_7 v5_8 v5_9 v7_12)
            have v1_7 := H.bin1_7.resolve_right (fun v1_7 => clash21 H v1_7 v2_7)
            rcases H.bin3_8 with v3_8|v3_8
            · have v3_9 := H.bin3_9.resolve_left (fun v3_9 => clash82 H v3_7 v3_8 v3_9)
              rcases H.bin6_9 with v6_9|v6_9
              · have v6_8 := H.bin6_8.resolve_left (fun v6_8 => clash11 H v6_8 v6_9)
                have v6_7 := H.bin6_7.resolve_left (fun v6_7 => clash10 H v6_7 v6_9)
                have v4_7 := H.bin4_7.resolve_right (fun v4_7 => clash104 H v2_7 v4_7 v6_7)
                have v7_13 := H.bin7_13.resolve_right (fun v7_13 => clash108 H v2_6 v6_7 v7_13)
                have v8_13 := H.bin8_13.resolve_right (fun v8_13 => clash118 H v2_5 v5_8 v2_6 v6_8 v2_7 v8_13)
                have v9_13 := H.bin9_13.resolve_left (fun v9_13 => clash7 H v7_13 v8_13 v9_13)
                have v4_9 := H.bin4_9.resolve_right (fun v4_9 => clash0 H v3_9 v4_9 v5_9 v9_13)
                have v1_9 := H.bin1_9.resolve_right (fun v1_9 => clash5 H v3_9 v9_13 v1_9)
                have v1_8 := H.bin1_8.resolve_left (fun v1_8 => clash66 H v1_7 v1_8 v1_9)
                have v4_8 := H.bin4_8.resolve_left (fun v4_8 => clash63 H v4_7 v4_8 v4_9)
                exact clash112 H v1_8 v4_8 v5_8 v6_8
              · have v4_9 := H.bin4_9.resolve_right (fun v4_9 => clash121 H v3_9 v4_9 v5_9 v6_9)
                have v1_9 := H.bin1_9.resolve_right (fun v1_9 => clash120 H v1_9 v3_9 v5_9 v6_9)
                have v9_13 := H.bin9_13.resolve_right (fun v9_13 => clash98 H v2_6 v6_9 v9_13)
                have v1_8 := H.bin1_8.resolve_left (fun v1_8 => clash66 H v1_7 v1_8 v1_9)
                have v4_8 := H.bin4_8.resolve_right (fun v4_8 => clash119 H v1_8 v4_8 v1_4)
                have v4_7 := H.bin4_7.resolve_left (fun v4_7 => clash63 H v4_7 v4_8 v4_9)
                have v6_8 := H.bin6_8.resolve_left (fun v6_8 => clash30 H v2_8 v3_8 v4_8 v6_8)
                have v7_13 := H.bin7_13.resolve_right (fun v7_13 => clash93 H v2_6 v2_7 v4_7 v6_8 v6_9 v7_13)
                have v8_13 := H.bin8_13.resolve_right (fun v8_13 => clash118 H v2_5 v5_8 v2_6 v6_8 v2_7 v8_13)
                exact clash7 H v7_13 v8_13 v9_13
            · have v3_9 := H.bin3_9.resolve_right (fun v3_9 => clash122 H v3_8 v3_9)
              have v1_8 := H.bin1_8.resolve_right (fun v1_8 => clash31 H v1_8 v3_8)
              have v4_8 := H.bin4_8.resolve_right (fun v4_8 => clash23 H v4_8 v5_8 v3_8)
              have v1_9 := H.bin1_9.resolve_left (fun v1_9 => clash66 H v1_7 v1_8 v1_9)
              have v6_8 := H.bin6_8.resolve_left (fun v6_8 => clash25 H v1_8 v2_8 v4_8 v6_8)
              have v8_13 := H.bin8_13.resolve_right (fun v8_13 => clash118 H v2_5 v5_8 v2_6 v6_8 v2_7 v8_13)
              have v4_9 := H.bin4_9.resolve_right (fun v4_9 => clash4 H v1_9 v4_9)
              have v4_7 := H.bin4_7.resolve_left (fun v4_7 => clash63 H v4_7 v4_8 v4_9)
              have v6_9 := H.bin6_9.resolve_left (fun v6_9 => clash3 H v2_9 v3_9 v4_9 v6_9)
              have v9_13 := H.bin9_13.resolve_right (fun v9_13 => clash98 H v2_6 v6_9 v9_13)
              have v7_13 := H.bin7_13.resolve_right (fun v7_13 => clash93 H v2_6 v2_7 v4_7 v6_8 v6_9 v7_13)
              exact clash7 H v7_13 v8_13 v9_13
        · have v5_8 := H.bin5_8.resolve_right (fun v5_8 => clash57 H v5_7 v5_8 v5_9)
          have v7_12 := H.bin7_12.resolve_right (fun v7_12 => clash88 H v2_5 v5_7 v7_12)
          have v8_12 := H.bin8_12.resolve_left (fun v8_12 => clash36 H v7_12 v8_12 v9_12)
          rcases H.bin2_7 with v2_7|v2_7
          · have v2_8 := H.bin2_8.resolve_left (fun v2_8 => clash64 H v2_7 v2_8 v2_9)
            have v3_8 := H.bin3_8.resolve_right (fun v3_8 => clash46 H v2_8 v3_8)
            have v6_8 := H.bin6_8.resolve_right (fun v6_8 => clash126 H v2_6 v6_8 v8_12 v2_8)
            have v4_8 := H.bin4_8.resolve_left (fun v4_8 => clash125 H v3_8 v4_8 v5_8 v6_8)
            have v1_8 := H.bin1_8.resolve_left (fun v1_8 => clash124 H v1_8 v3_8 v5_8 v6_8)
            exact clash119 H v1_8 v4_8 v1_4
          · have v2_8 := H.bin2_8.resolve_right (fun v2_8 => clash123 H v2_7 v2_8)
            have v6_7 := H.bin6_7.resolve_right (fun v6_7 => clash85 H v2_7 v5_7 v6_7)
            have v6_8 := H.bin6_8.resolve_left (fun v6_8 => clash22 H v6_7 v6_8)
            rcases H.bin1_8 with v1_8|v1_8
            · have v4_8 := H.bin4_8.resolve_left (fun v4_8 => clash43 H v1_8 v2_8 v4_8 v5_8)
              have v3_8 := H.bin3_8.resolve_left (fun v3_8 => clash42 H v1_8 v2_8 v3_8 v5_8)
              exact clash41 H v3_8 v4_8 v6_8 v8_12
            · have v3_8 := H.bin3_8.resolve_right (fun v3_8 => clash31 H v1_8 v3_8)
              have v4_8 := H.bin4_8.resolve_right (fun v4_8 => clash119 H v1_8 v4_8 v1_4)
              exact clash127 H v2_8 v3_8 v4_8 v5_8
      · have v6_9 := H.bin6_9.resolve_right (fun v6_9 => clash128 H v2_5 v5_9 v2_6 v6_9 v2_9)
        have v9_13 := H.bin9_13.resolve_right (fun v9_13 => clash6 H v2_5 v5_9 v9_13 v2_9)
        have v6_8 := H.bin6_8.resolve_left (fun v6_8 => clash11 H v6_8 v6_9)
        have v6_7 := H.bin6_7.resolve_left (fun v6_7 => clash10 H v6_7 v6_9)
        have v7_13 := H.bin7_13.resolve_right (fun v7_13 => clash108 H v2_6 v6_7 v7_13)
        have v8_13 := H.bin8_13.resolve_right (fun v8_13 => clash97 H v2_6 v6_8 v8_13)
        exact clash7 H v7_13 v8_13 v9_13

end Sheet
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple
