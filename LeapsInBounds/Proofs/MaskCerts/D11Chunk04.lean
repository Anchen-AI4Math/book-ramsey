module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P1 P1 P2 P3 P3` of degree 11. -/
def csP11032 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11032 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 1111111
    | _ => 0
  | 1 => match j with
    | 1 => 1111111
    | _ => 0
  | 2 => match j with
    | 2 => 1111111
    | _ => 0
  | 3 => match j with
    | 4 => 2222222
    | 6 => 1111111
    | 9 => 1111111
    | _ => 0
  | 4 => match j with
    | 6 => 1111111
    | 9 => 1111111
    | _ => 0
  | 5 => match j with
    | 6 => 1666667
    | 7 => 2222222
    | 9 => 555556
    | _ => 0
  | 6 => match j with
    | 7 => 1666667
    | 8 => 555556
    | 9 => 1111111
    | 10 => 555556
    | _ => 0
  | 7 => match j with
    | 9 => 555556
    | _ => 0
  | 8 => match j with
    | 9 => 1666667
    | 10 => 2222222
    | _ => 0
  | 9 => match j with
    | 10 => 1666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P2 P3 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11032 : checkList 11 csP11032 wtP11032 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P2 P3 C3` of degree 11. -/
def csP11033 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11033 (i j : ℕ) : ℕ :=
  match i with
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

/- The reflected certificate of `P1 P1 P1 P2 P3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11033 : checkList 11 csP11033 wtP11033 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P2 C3 C3` of degree 11. -/
def csP11034 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11034 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P2 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11034 : checkList 11 csP11034 wtP11034 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P2 P6` of degree 11. -/
def csP11035 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11035 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 263158
    | 3 => 526316
    | 4 => 526316
    | 5 => 263158
    | 10 => 263158
    | _ => 0
  | 1 => match j with
    | 1 => 263158
    | 3 => 526316
    | 4 => 526316
    | 5 => 263158
    | 10 => 263158
    | _ => 0
  | 2 => match j with
    | 2 => 263158
    | 3 => 526316
    | 4 => 526316
    | 5 => 263158
    | 10 => 263158
    | _ => 0
  | 3 => match j with
    | 4 => 1578947
    | 6 => 789474
    | 9 => 789474
    | _ => 0
  | 4 => match j with
    | 6 => 789474
    | 9 => 789474
    | _ => 0
  | 5 => match j with
    | 6 => 1578947
    | 7 => 1578947
    | _ => 0
  | 6 => match j with
    | 7 => 1842105
    | 8 => 263158
    | 9 => 1315789
    | _ => 0
  | 7 => match j with
    | 9 => 263158
    | _ => 0
  | 8 => match j with
    | 9 => 1842105
    | 10 => 1578947
    | _ => 0
  | 9 => match j with
    | 10 => 1578947
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P2 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11035 : checkList 11 csP11035 wtP11035 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P2 C6` of degree 11. -/
def csP11036 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11036 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 3809524
    | 5 => 476190
    | 6 => 476190
    | 7 => 476190
    | 8 => 476190
    | 9 => 476190
    | 10 => 476190
    | _ => 0
  | 4 => match j with
    | 5 => 476190
    | 6 => 476190
    | 7 => 476190
    | 8 => 476190
    | 9 => 476190
    | 10 => 476190
    | _ => 0
  | 5 => match j with
    | 6 => 3333333
    | 7 => 2380952
    | 9 => 2380952
    | 10 => 3333333
    | _ => 0
  | 6 => match j with
    | 7 => 3333333
    | 8 => 2380952
    | 10 => 2380952
    | _ => 0
  | 7 => match j with
    | 8 => 3333333
    | 9 => 2380952
    | _ => 0
  | 8 => match j with
    | 9 => 3333333
    | 10 => 2380952
    | _ => 0
  | 9 => match j with
    | 10 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P2 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11036 : checkList 11 csP11036 wtP11036 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P3 P5` of degree 11. -/
def csP11037 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11037 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 1818182
    | 5 => 1818182
    | _ => 0
  | 4 => match j with
    | 5 => 1818182
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | _ => 0
  | 6 => match j with
    | 7 => 909091
    | 8 => 909091
    | _ => 0
  | 7 => match j with
    | 8 => 1818182
    | 9 => 909091
    | _ => 0
  | 8 => match j with
    | 9 => 1818182
    | 10 => 909091
    | _ => 0
  | 9 => match j with
    | 10 => 909091
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11037 : checkList 11 csP11037 wtP11037 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P3 C5` of degree 11. -/
def csP11038 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11038 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11038 : checkList 11 csP11038 wtP11038 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 C3 P5` of degree 11. -/
def csP11039 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11039 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 444444
    | 4 => 444444
    | 5 => 444444
    | _ => 0
  | 1 => match j with
    | 3 => 444444
    | 4 => 444444
    | 5 => 444444
    | _ => 0
  | 2 => match j with
    | 3 => 444444
    | 4 => 444444
    | 5 => 444444
    | _ => 0
  | 3 => match j with
    | 6 => 222222
    | 7 => 888889
    | 8 => 888889
    | 9 => 888889
    | 10 => 222222
    | _ => 0
  | 4 => match j with
    | 6 => 222222
    | 7 => 888889
    | 8 => 888889
    | 9 => 888889
    | 10 => 222222
    | _ => 0
  | 5 => match j with
    | 6 => 222222
    | 7 => 888889
    | 8 => 888889
    | 9 => 888889
    | 10 => 222222
    | _ => 0
  | 6 => match j with
    | 7 => 1777778
    | 8 => 1333333
    | _ => 0
  | 7 => match j with
    | 8 => 2666667
    | 9 => 1777778
    | _ => 0
  | 8 => match j with
    | 9 => 2666667
    | 10 => 1333333
    | _ => 0
  | 9 => match j with
    | 10 => 1777778
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 C3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11039 : checkList 11 csP11039 wtP11039 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
