module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P2 P2 P2 C4` of degree 11. -/
def csP11072 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11072 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 909091
    | 2 => 909091
    | 3 => 909091
    | 4 => 909091
    | 5 => 909091
    | 6 => 909091
    | _ => 0
  | 1 => match j with
    | 2 => 5454545
    | 3 => 3636364
    | 4 => 3636364
    | 5 => 3636364
    | 6 => 3636364
    | _ => 0
  | 2 => match j with
    | 3 => 3636364
    | 4 => 3636364
    | 5 => 3636364
    | 6 => 3636364
    | _ => 0
  | 3 => match j with
    | 4 => 5454545
    | 5 => 3636364
    | 6 => 3636364
    | _ => 0
  | 4 => match j with
    | 5 => 3636364
    | 6 => 3636364
    | _ => 0
  | 5 => match j with
    | 6 => 5454545
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P2 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11072 : checkList 11 csP11072 wtP11072 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 P3 P3` of degree 11. -/
def csP11073 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 3, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11073 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 2857143
    | 6 => 1428571
    | 9 => 1428571
    | _ => 0
  | 2 => match j with
    | 6 => 1428571
    | 9 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 2857143
    | 6 => 1428571
    | 9 => 1428571
    | _ => 0
  | 4 => match j with
    | 6 => 1428571
    | 9 => 1428571
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | 7 => 2857143
    | _ => 0
  | 6 => match j with
    | 7 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | 10 => 2857143
    | _ => 0
  | 9 => match j with
    | 10 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P3 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11073 : checkList 11 csP11073 wtP11073 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 P3 C3` of degree 11. -/
def csP11074 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11074 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 8571429
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 2 => match j with
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 8571429
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 4 => match j with
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11074 : checkList 11 csP11074 wtP11074 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 C3 C3` of degree 11. -/
def csP11075 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11075 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | _ => 0
  | 6 => match j with
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | _ => 0
  | 7 => match j with
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11075 : checkList 11 csP11075 wtP11075 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 P6` of degree 11. -/
def csP11076 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11076 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 6666667
    | 3 => 3333333
    | 4 => 3333333
    | _ => 0
  | 2 => match j with
    | 3 => 3333333
    | 4 => 3333333
    | _ => 0
  | 3 => match j with
    | 4 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11076 : checkList 11 csP11076 wtP11076 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 C6` of degree 11. -/
def csP11077 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11077 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 4545455
    | 7 => 3636364
    | 8 => 1818182
    | 9 => 3636364
    | 10 => 4545455
    | _ => 0
  | 6 => match j with
    | 7 => 4545455
    | 8 => 3636364
    | 9 => 1818182
    | 10 => 3636364
    | _ => 0
  | 7 => match j with
    | 8 => 4545455
    | 9 => 3636364
    | 10 => 1818182
    | _ => 0
  | 8 => match j with
    | 9 => 4545455
    | 10 => 3636364
    | _ => 0
  | 9 => match j with
    | 10 => 4545455
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11077 : checkList 11 csP11077 wtP11077 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P3 P5` of degree 11. -/
def csP11078 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11078 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 192308
    | 5 => 192308
    | _ => 0
  | 1 => match j with
    | 2 => 384615
    | 7 => 192308
    | 9 => 192308
    | _ => 0
  | 2 => match j with
    | 7 => 192308
    | 9 => 192308
    | _ => 0
  | 3 => match j with
    | 4 => 1346154
    | 5 => 1538462
    | _ => 0
  | 4 => match j with
    | 5 => 1346154
    | 7 => 961538
    | 8 => 769231
    | 9 => 961538
    | _ => 0
  | 6 => match j with
    | 7 => 1153846
    | 8 => 1153846
    | _ => 0
  | 7 => match j with
    | 8 => 1538462
    | 9 => 769231
    | _ => 0
  | 8 => match j with
    | 9 => 1538462
    | 10 => 1153846
    | _ => 0
  | 9 => match j with
    | 10 => 1153846
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11078 : checkList 11 csP11078 wtP11078 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P3 C5` of degree 11. -/
def csP11079 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11079 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P2 P3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11079 : checkList 11 csP11079 wtP11079 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
