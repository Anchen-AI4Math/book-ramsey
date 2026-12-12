module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P10` of degree 11. -/
def csP11104 : List Comp := [Comp.path 1, Comp.path 10]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11104 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 185185
    | 10 => 185185
    | _ => 0
  | 1 => match j with
    | 2 => 1111111
    | 3 => 925926
    | _ => 0
  | 2 => match j with
    | 3 => 1296296
    | 4 => 555556
    | 5 => 555556
    | 6 => 555556
    | 7 => 370370
    | 9 => 370370
    | _ => 0
  | 3 => match j with
    | 4 => 555556
    | 5 => 555556
    | 6 => 185185
    | _ => 0
  | 4 => match j with
    | 5 => 1111111
    | 6 => 740741
    | 7 => 370370
    | 9 => 370370
    | _ => 0
  | 5 => match j with
    | 6 => 1111111
    | 7 => 740741
    | 8 => 185185
    | 9 => 555556
    | _ => 0
  | 6 => match j with
    | 7 => 1111111
    | 8 => 555556
    | 9 => 555556
    | _ => 0
  | 7 => match j with
    | 8 => 555556
    | 9 => 555556
    | _ => 0
  | 8 => match j with
    | 9 => 1296296
    | 10 => 925926
    | _ => 0
  | 9 => match j with
    | 10 => 1111111
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P10`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11104 : checkList 11 csP11104 wtP11104 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C10` of degree 11. -/
def csP11105 : List Comp := [Comp.path 1, Comp.cycle 10]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11105 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 5970149
    | 3 => 3582090
    | 4 => 447761
    | 5 => 447761
    | 6 => 447761
    | 7 => 447761
    | 8 => 447761
    | 9 => 3582090
    | 10 => 5970149
    | _ => 0
  | 2 => match j with
    | 3 => 5970149
    | 4 => 3582090
    | 5 => 447761
    | 6 => 447761
    | 7 => 447761
    | 8 => 447761
    | 9 => 447761
    | 10 => 3582090
    | _ => 0
  | 3 => match j with
    | 4 => 5970149
    | 5 => 3582090
    | 6 => 447761
    | 7 => 447761
    | 8 => 447761
    | 9 => 447761
    | 10 => 447761
    | _ => 0
  | 4 => match j with
    | 5 => 5970149
    | 6 => 3582090
    | 7 => 447761
    | 8 => 447761
    | 9 => 447761
    | 10 => 447761
    | _ => 0
  | 5 => match j with
    | 6 => 5970149
    | 7 => 3582090
    | 8 => 447761
    | 9 => 447761
    | 10 => 447761
    | _ => 0
  | 6 => match j with
    | 7 => 5970149
    | 8 => 3582090
    | 9 => 447761
    | 10 => 447761
    | _ => 0
  | 7 => match j with
    | 8 => 5970149
    | 9 => 3582090
    | 10 => 447761
    | _ => 0
  | 8 => match j with
    | 9 => 5970149
    | 10 => 3582090
    | _ => 0
  | 9 => match j with
    | 10 => 5970149
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C10`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11105 : checkList 11 csP11105 wtP11105 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P2 P2 P3` of degree 11. -/
def csP11106 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11106 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 6666667
    | 2 => 3333333
    | 3 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | 6 => 3333333
    | 7 => 3333333
    | _ => 0
  | 1 => match j with
    | 2 => 3333333
    | 3 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | 6 => 3333333
    | 7 => 3333333
    | _ => 0
  | 2 => match j with
    | 3 => 6666667
    | 4 => 3333333
    | 5 => 3333333
    | 6 => 3333333
    | 7 => 3333333
    | _ => 0
  | 3 => match j with
    | 4 => 3333333
    | 5 => 3333333
    | 6 => 3333333
    | 7 => 3333333
    | _ => 0
  | 4 => match j with
    | 5 => 6666667
    | 6 => 3333333
    | 7 => 3333333
    | _ => 0
  | 5 => match j with
    | 6 => 3333333
    | 7 => 3333333
    | _ => 0
  | 6 => match j with
    | 7 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P2 P2 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11106 : checkList 11 csP11106 wtP11106 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P2 P2 C3` of degree 11. -/
def csP11107 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11107 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 8571429
    | 2 => 1428571
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | 1 => match j with
    | 2 => 1428571
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | 2 => match j with
    | 3 => 8571429
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 8571429
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | 5 => match j with
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | 6 => match j with
    | 7 => 8571429
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P2 P2 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11107 : checkList 11 csP11107 wtP11107 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P2 P5` of degree 11. -/
def csP11108 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11108 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 8000000
    | 2 => 2000000
    | 3 => 2000000
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 1 => match j with
    | 2 => 2000000
    | 3 => 2000000
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 2 => match j with
    | 3 => 8000000
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 3 => match j with
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 4 => match j with
    | 5 => 8000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P2 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11108 : checkList 11 csP11108 wtP11108 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P2 C5` of degree 11. -/
def csP11109 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11109 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 8000000
    | 2 => 2000000
    | 3 => 2000000
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 1 => match j with
    | 2 => 2000000
    | 3 => 2000000
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 2 => match j with
    | 3 => 8000000
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 3 => match j with
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 4 => match j with
    | 5 => 8000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P2 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11109 : checkList 11 csP11109 wtP11109 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P3 P4` of degree 11. -/
def csP11110 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11110 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 6666667
    | 2 => 3333333
    | 3 => 3333333
    | _ => 0
  | 1 => match j with
    | 2 => 3333333
    | 3 => 3333333
    | _ => 0
  | 2 => match j with
    | 3 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11110 : checkList 11 csP11110 wtP11110 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P3 C4` of degree 11. -/
def csP11111 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11111 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 6666667
    | 2 => 3333333
    | 3 => 3333333
    | _ => 0
  | 1 => match j with
    | 2 => 3333333
    | 3 => 3333333
    | _ => 0
  | 2 => match j with
    | 3 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11111 : checkList 11 csP11111 wtP11111 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
