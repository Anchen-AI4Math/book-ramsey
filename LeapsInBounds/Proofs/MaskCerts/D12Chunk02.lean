module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P2 C3 P6` of degree 12. -/
def csP12122 : List Comp := [Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12122 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 6451613
    | 3 => 860215
    | 4 => 860215
    | 5 => 860215
    | 7 => 322581
    | 10 => 322581
    | _ => 0
  | 2 => match j with
    | 3 => 860215
    | 4 => 860215
    | 5 => 860215
    | 7 => 322581
    | 10 => 322581
    | _ => 0
  | 3 => match j with
    | 6 => 645161
    | 7 => 430108
    | 10 => 430108
    | 11 => 645161
    | _ => 0
  | 4 => match j with
    | 6 => 645161
    | 7 => 430108
    | 10 => 430108
    | 11 => 645161
    | _ => 0
  | 5 => match j with
    | 6 => 645161
    | 7 => 430108
    | 10 => 430108
    | 11 => 645161
    | _ => 0
  | 6 => match j with
    | 7 => 1290323
    | _ => 0
  | 10 => match j with
    | 11 => 1290323
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 C3 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12122 : checkList 12 csP12122 wtP12122 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 C3 C6` of degree 12. -/
def csP12123 : List Comp := [Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12123 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 5538462
    | _ => 0
  | 3 => match j with
    | 6 => 1076923
    | 7 => 1076923
    | 8 => 1076923
    | 9 => 1076923
    | 10 => 1076923
    | 11 => 1076923
    | _ => 0
  | 4 => match j with
    | 6 => 1076923
    | 7 => 1076923
    | 8 => 1076923
    | 9 => 1076923
    | 10 => 1076923
    | 11 => 1076923
    | _ => 0
  | 5 => match j with
    | 6 => 1076923
    | 7 => 1076923
    | 8 => 1076923
    | 9 => 1076923
    | 10 => 1076923
    | 11 => 1076923
    | _ => 0
  | 6 => match j with
    | 7 => 2461538
    | 8 => 923077
    | 10 => 923077
    | 11 => 2461538
    | _ => 0
  | 7 => match j with
    | 8 => 2461538
    | 9 => 923077
    | 11 => 923077
    | _ => 0
  | 8 => match j with
    | 9 => 2461538
    | 10 => 923077
    | _ => 0
  | 9 => match j with
    | 10 => 2461538
    | 11 => 923077
    | _ => 0
  | 10 => match j with
    | 11 => 2461538
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 C3 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12123 : checkList 12 csP12123 wtP12123 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P4 P5` of degree 12. -/
def csP12124 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 4, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12124 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 3333333
    | 4 => 1395349
    | 5 => 1395349
    | 7 => 387597
    | 8 => 193798
    | 10 => 193798
    | 11 => 387597
    | _ => 0
  | 2 => match j with
    | 4 => 1395349
    | 5 => 1395349
    | 7 => 387597
    | 8 => 193798
    | 10 => 193798
    | 11 => 387597
    | _ => 0
  | 3 => match j with
    | 4 => 77519
    | 6 => 542636
    | _ => 0
  | 4 => match j with
    | 5 => 3178295
    | 8 => 232558
    | 10 => 232558
    | _ => 0
  | 5 => match j with
    | 6 => 77519
    | 8 => 232558
    | 10 => 232558
    | _ => 0
  | 7 => match j with
    | 8 => 387597
    | 9 => 271318
    | _ => 0
  | 9 => match j with
    | 11 => 271318
    | _ => 0
  | 10 => match j with
    | 11 => 387597
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P4 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12124 : checkList 12 csP12124 wtP12124 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P4 C5` of degree 12. -/
def csP12125 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 4, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12125 (i j : ℕ) : ℕ :=
  match i with
  | 7 => match j with
    | 8 => 7142857
    | 9 => 2857143
    | 10 => 2857143
    | 11 => 7142857
    | _ => 0
  | 8 => match j with
    | 9 => 7142857
    | 10 => 2857143
    | 11 => 2857143
    | _ => 0
  | 9 => match j with
    | 10 => 7142857
    | 11 => 2857143
    | _ => 0
  | 10 => match j with
    | 11 => 7142857
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P4 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12125 : checkList 12 csP12125 wtP12125 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 C4 P5` of degree 12. -/
def csP12126 : List Comp := [Comp.path 1, Comp.path 2, Comp.cycle 4, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12126 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 2222222
    | 5 => 2222222
    | 6 => 2222222
    | _ => 0
  | 4 => match j with
    | 5 => 2222222
    | 6 => 2222222
    | _ => 0
  | 5 => match j with
    | 6 => 2222222
    | _ => 0
  | 7 => match j with
    | 8 => 1111111
    | 11 => 2222222
    | _ => 0
  | 8 => match j with
    | 10 => 2222222
    | _ => 0
  | 10 => match j with
    | 11 => 1111111
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 C4 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12126 : checkList 12 csP12126 wtP12126 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 C4 C5` of degree 12. -/
def csP12127 : List Comp := [Comp.path 1, Comp.path 2, Comp.cycle 4, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12127 (i j : ℕ) : ℕ :=
  match i with
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | 10 => 5000000
    | 11 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | 10 => 5000000
    | 11 => 5000000
    | _ => 0
  | 9 => match j with
    | 10 => 5000000
    | 11 => 5000000
    | _ => 0
  | 10 => match j with
    | 11 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 C4 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12127 : checkList 12 csP12127 wtP12127 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P9` of degree 12. -/
def csP12128 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 9]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12128 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 2477876
    | 3 => 796460
    | 4 => 619469
    | 6 => 707965
    | 8 => 707965
    | 10 => 619469
    | 11 => 796460
    | _ => 0
  | 2 => match j with
    | 3 => 796460
    | 4 => 619469
    | 6 => 707965
    | 8 => 707965
    | 10 => 619469
    | 11 => 796460
    | _ => 0
  | 3 => match j with
    | 4 => 1150442
    | 5 => 265487
    | _ => 0
  | 4 => match j with
    | 5 => 530973
    | 6 => 353982
    | 7 => 176991
    | 10 => 530973
    | _ => 0
  | 5 => match j with
    | 6 => 353982
    | 7 => 973451
    | 8 => 176991
    | _ => 0
  | 6 => match j with
    | 7 => 884956
    | 9 => 176991
    | _ => 0
  | 7 => match j with
    | 8 => 884956
    | 9 => 973451
    | 10 => 176991
    | _ => 0
  | 8 => match j with
    | 9 => 353982
    | 10 => 353982
    | _ => 0
  | 9 => match j with
    | 10 => 530973
    | 11 => 265487
    | _ => 0
  | 10 => match j with
    | 11 => 1150442
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P9`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12128 : checkList 12 csP12128 wtP12128 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 C9` of degree 12. -/
def csP12129 : List Comp := [Comp.path 1, Comp.path 2, Comp.cycle 9]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12129 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 6153846
    | 5 => 3846154
    | 10 => 3846154
    | 11 => 6153846
    | _ => 0
  | 4 => match j with
    | 5 => 6153846
    | 6 => 3846154
    | 11 => 3846154
    | _ => 0
  | 5 => match j with
    | 6 => 6153846
    | 7 => 3846154
    | _ => 0
  | 6 => match j with
    | 7 => 6153846
    | 8 => 3846154
    | _ => 0
  | 7 => match j with
    | 8 => 6153846
    | 9 => 3846154
    | _ => 0
  | 8 => match j with
    | 9 => 6153846
    | 10 => 3846154
    | _ => 0
  | 9 => match j with
    | 10 => 6153846
    | 11 => 3846154
    | _ => 0
  | 10 => match j with
    | 11 => 6153846
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 C9`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12129 : checkList 12 csP12129 wtP12129 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
