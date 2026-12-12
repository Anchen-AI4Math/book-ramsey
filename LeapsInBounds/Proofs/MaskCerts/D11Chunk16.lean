module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P2 P9` of degree 11. -/
def csP11128 : List Comp := [Comp.path 2, Comp.path 9]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11128 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 3333333
    | 3 => 1666667
    | 9 => 1666667
    | _ => 0
  | 1 => match j with
    | 3 => 1666667
    | 9 => 1666667
    | _ => 0
  | 2 => match j with
    | 3 => 1666667
    | 4 => 1666667
    | _ => 0
  | 3 => match j with
    | 4 => 1666667
    | _ => 0
  | 8 => match j with
    | 9 => 1666667
    | 10 => 1666667
    | _ => 0
  | 9 => match j with
    | 10 => 1666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P9`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11128 : checkList 11 csP11128 wtP11128 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C9` of degree 11. -/
def csP11129 : List Comp := [Comp.path 2, Comp.cycle 9]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11129 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 923483
    | 2 => 343008
    | 3 => 343008
    | 4 => 343008
    | 5 => 343008
    | 6 => 343008
    | 7 => 343008
    | 8 => 343008
    | 9 => 343008
    | 10 => 343008
    | _ => 0
  | 1 => match j with
    | 2 => 343008
    | 3 => 343008
    | 4 => 343008
    | 5 => 343008
    | 6 => 343008
    | 7 => 343008
    | 8 => 343008
    | 9 => 343008
    | 10 => 343008
    | _ => 0
  | 2 => match j with
    | 3 => 4511873
    | 4 => 2875989
    | 5 => 1345646
    | 6 => 1345646
    | 7 => 1345646
    | 8 => 1345646
    | 9 => 2875989
    | 10 => 4511873
    | _ => 0
  | 3 => match j with
    | 4 => 4511873
    | 5 => 2875989
    | 6 => 1345646
    | 7 => 1345646
    | 8 => 1345646
    | 9 => 1345646
    | 10 => 2875989
    | _ => 0
  | 4 => match j with
    | 5 => 4511873
    | 6 => 2875989
    | 7 => 1345646
    | 8 => 1345646
    | 9 => 1345646
    | 10 => 1345646
    | _ => 0
  | 5 => match j with
    | 6 => 4511873
    | 7 => 2875989
    | 8 => 1345646
    | 9 => 1345646
    | 10 => 1345646
    | _ => 0
  | 6 => match j with
    | 7 => 4511873
    | 8 => 2875989
    | 9 => 1345646
    | 10 => 1345646
    | _ => 0
  | 7 => match j with
    | 8 => 4511873
    | 9 => 2875989
    | 10 => 1345646
    | _ => 0
  | 8 => match j with
    | 9 => 4511873
    | 10 => 2875989
    | _ => 0
  | 9 => match j with
    | 10 => 4511873
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 C9`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11129 : checkList 11 csP11129 wtP11129 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P3 P5` of degree 11. -/
def csP11130 : List Comp := [Comp.path 3, Comp.path 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11130 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 1860465
    | 2 => 1860465
    | _ => 0
  | 1 => match j with
    | 2 => 1860465
    | 4 => 930233
    | 7 => 697674
    | 8 => 465116
    | 9 => 697674
    | _ => 0
  | 3 => match j with
    | 4 => 1860465
    | 5 => 1860465
    | _ => 0
  | 4 => match j with
    | 5 => 1860465
    | 7 => 697674
    | 8 => 465116
    | 9 => 697674
    | _ => 0
  | 6 => match j with
    | 7 => 930233
    | 8 => 1162791
    | _ => 0
  | 7 => match j with
    | 8 => 1627907
    | 9 => 465116
    | _ => 0
  | 8 => match j with
    | 9 => 1627907
    | 10 => 1162791
    | _ => 0
  | 9 => match j with
    | 10 => 930233
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11130 : checkList 11 csP11130 wtP11130 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P3 C5` of degree 11. -/
def csP11131 : List Comp := [Comp.path 3, Comp.path 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11131 (i j : ℕ) : ℕ :=
  match i with
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | 10 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | 10 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | 10 => 5000000
    | _ => 0
  | 9 => match j with
    | 10 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11131 : checkList 11 csP11131 wtP11131 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 C3 P5` of degree 11. -/
def csP11132 : List Comp := [Comp.path 3, Comp.cycle 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11132 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 7 => 1428571
    | 9 => 1428571
    | _ => 0
  | 4 => match j with
    | 7 => 1428571
    | 9 => 1428571
    | _ => 0
  | 5 => match j with
    | 7 => 1428571
    | 9 => 1428571
    | _ => 0
  | 6 => match j with
    | 7 => 2857143
    | 8 => 2857143
    | _ => 0
  | 7 => match j with
    | 8 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | 10 => 2857143
    | _ => 0
  | 9 => match j with
    | 10 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 C3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11132 : checkList 11 csP11132 wtP11132 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 C3 C5` of degree 11. -/
def csP11133 : List Comp := [Comp.path 3, Comp.cycle 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11133 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 6 => 2500000
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | _ => 0
  | 4 => match j with
    | 6 => 2500000
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | _ => 0
  | 5 => match j with
    | 6 => 2500000
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | _ => 0
  | 6 => match j with
    | 7 => 7500000
    | 10 => 7500000
    | _ => 0
  | 7 => match j with
    | 8 => 7500000
    | _ => 0
  | 8 => match j with
    | 9 => 7500000
    | _ => 0
  | 9 => match j with
    | 10 => 7500000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 C3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11133 : checkList 11 csP11133 wtP11133 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P4 P4` of degree 11. -/
def csP11134 : List Comp := [Comp.path 3, Comp.path 4, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11134 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 1739130
    | 2 => 1739130
    | _ => 0
  | 1 => match j with
    | 2 => 1739130
    | 3 => 108696
    | 4 => 652174
    | 5 => 652174
    | 6 => 108696
    | 7 => 108696
    | 8 => 652174
    | 9 => 652174
    | 10 => 108696
    | _ => 0
  | 3 => match j with
    | 4 => 1304348
    | 5 => 978261
    | _ => 0
  | 4 => match j with
    | 5 => 2826087
    | 6 => 978261
    | 8 => 652174
    | 9 => 652174
    | _ => 0
  | 5 => match j with
    | 6 => 1304348
    | 8 => 652174
    | 9 => 652174
    | _ => 0
  | 7 => match j with
    | 8 => 1304348
    | 9 => 978261
    | _ => 0
  | 8 => match j with
    | 9 => 2826087
    | 10 => 978261
    | _ => 0
  | 9 => match j with
    | 10 => 1304348
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P4 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11134 : checkList 11 csP11134 wtP11134 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P4 C4` of degree 11. -/
def csP11135 : List Comp := [Comp.path 3, Comp.path 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11135 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 952381
    | 2 => 1904762
    | _ => 0
  | 1 => match j with
    | 2 => 952381
    | 4 => 952381
    | 5 => 952381
    | _ => 0
  | 4 => match j with
    | 5 => 1904762
    | 7 => 476190
    | 8 => 476190
    | 9 => 476190
    | 10 => 476190
    | _ => 0
  | 5 => match j with
    | 7 => 476190
    | 8 => 476190
    | 9 => 476190
    | 10 => 476190
    | _ => 0
  | 7 => match j with
    | 8 => 1904762
    | 9 => 1904762
    | 10 => 1904762
    | _ => 0
  | 8 => match j with
    | 9 => 1904762
    | 10 => 1904762
    | _ => 0
  | 9 => match j with
    | 10 => 1904762
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11135 : checkList 11 csP11135 wtP11135 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
