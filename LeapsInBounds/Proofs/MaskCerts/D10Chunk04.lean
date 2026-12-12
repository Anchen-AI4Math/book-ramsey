module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 C4 C5` of degree 10. -/
def csP10067 : List Comp := [Comp.path 1, Comp.cycle 4, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10067 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 5000000
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C4 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10067 : checkList 10 csP10067 wtP10067 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P9` of degree 10. -/
def csP10068 : List Comp := [Comp.path 1, Comp.path 9]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10068 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 769231
    | 3 => 769231
    | _ => 0
  | 2 => match j with
    | 3 => 1538462
    | 4 => 769231
    | 5 => 769231
    | _ => 0
  | 3 => match j with
    | 4 => 769231
    | 5 => 769231
    | _ => 0
  | 4 => match j with
    | 5 => 2307692
    | 6 => 1538462
    | _ => 0
  | 5 => match j with
    | 6 => 2307692
    | 7 => 769231
    | 8 => 769231
    | _ => 0
  | 6 => match j with
    | 7 => 769231
    | 8 => 769231
    | _ => 0
  | 7 => match j with
    | 8 => 1538462
    | 9 => 769231
    | _ => 0
  | 8 => match j with
    | 9 => 769231
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P9`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10068 : checkList 10 csP10068 wtP10068 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P2 C4` of degree 10. -/
def csP10072 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10072 (i j : ℕ) : ℕ :=
  match i with
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P2 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10072 : checkList 10 csP10072 wtP10072 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P3 P3` of degree 10. -/
def csP10073 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 3, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10073 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 2857143
    | 5 => 1428571
    | 8 => 1428571
    | _ => 0
  | 1 => match j with
    | 5 => 1428571
    | 8 => 1428571
    | _ => 0
  | 2 => match j with
    | 3 => 2857143
    | 5 => 1428571
    | 8 => 1428571
    | _ => 0
  | 3 => match j with
    | 5 => 1428571
    | 8 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 2857143
    | 6 => 2857143
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | _ => 0
  | 7 => match j with
    | 8 => 2857143
    | 9 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P3 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10073 : checkList 10 csP10073 wtP10073 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P3 C3` of degree 10. -/
def csP10074 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10074 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 6666667
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | 1 => match j with
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | 2 => match j with
    | 3 => 6666667
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | 3 => match j with
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10074 : checkList 10 csP10074 wtP10074 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 C3 C3` of degree 10. -/
def csP10075 : List Comp := [Comp.path 2, Comp.path 2, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10075 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 7142857
    | _ => 0
  | 2 => match j with
    | 3 => 7142857
    | _ => 0
  | 4 => match j with
    | 7 => 2857143
    | 8 => 2857143
    | 9 => 2857143
    | _ => 0
  | 5 => match j with
    | 7 => 2857143
    | 8 => 2857143
    | 9 => 2857143
    | _ => 0
  | 6 => match j with
    | 7 => 2857143
    | 8 => 2857143
    | 9 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10075 : checkList 10 csP10075 wtP10075 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P6` of degree 10. -/
def csP10076 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10076 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 1428571
    | 6 => 1428571
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 6 => match j with
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 7 => match j with
    | 8 => 2857143
    | 9 => 1428571
    | _ => 0
  | 8 => match j with
    | 9 => 1428571
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10076 : checkList 10 csP10076 wtP10076 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 C6` of degree 10. -/
def csP10077 : List Comp := [Comp.path 2, Comp.path 2, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10077 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 5000000
    | 6 => 3333333
    | 7 => 1666667
    | 8 => 3333333
    | 9 => 5000000
    | _ => 0
  | 5 => match j with
    | 6 => 5000000
    | 7 => 3333333
    | 8 => 1666667
    | 9 => 3333333
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 3333333
    | 9 => 1666667
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 3333333
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10077 : checkList 10 csP10077 wtP10077 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P3 P5` of degree 10. -/
def csP10078 : List Comp := [Comp.path 2, Comp.path 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10078 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 1818182
    | 4 => 1818182
    | _ => 0
  | 3 => match j with
    | 4 => 1818182
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | _ => 0
  | 5 => match j with
    | 6 => 909091
    | 7 => 909091
    | _ => 0
  | 6 => match j with
    | 7 => 1818182
    | 8 => 909091
    | _ => 0
  | 7 => match j with
    | 8 => 1818182
    | 9 => 909091
    | _ => 0
  | 8 => match j with
    | 9 => 909091
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10078 : checkList 10 csP10078 wtP10078 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P3 C5` of degree 10. -/
def csP10079 : List Comp := [Comp.path 2, Comp.path 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10079 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 5000000
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10079 : checkList 10 csP10079 wtP10079 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C3 P5` of degree 10. -/
def csP10080 : List Comp := [Comp.path 2, Comp.cycle 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10080 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 6 => 1428571
    | 8 => 1428571
    | _ => 0
  | 3 => match j with
    | 6 => 1428571
    | 8 => 1428571
    | _ => 0
  | 4 => match j with
    | 6 => 1428571
    | 8 => 1428571
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | 7 => 2857143
    | _ => 0
  | 6 => match j with
    | 7 => 2857143
    | _ => 0
  | 7 => match j with
    | 8 => 2857143
    | 9 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 C3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10080 : checkList 10 csP10080 wtP10080 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C3 C5` of degree 10. -/
def csP10081 : List Comp := [Comp.path 2, Comp.cycle 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10081 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 5000000
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 C3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10081 : checkList 10 csP10081 wtP10081 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P4 P4` of degree 10. -/
def csP10082 : List Comp := [Comp.path 2, Comp.path 4, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10082 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 2 => 1034483
    | 3 => 1839080
    | 4 => 1839080
    | 5 => 229885
    | 6 => 229885
    | 7 => 459770
    | 8 => 459770
    | 9 => 229885
    | _ => 0
  | 3 => match j with
    | 4 => 3678161
    | 5 => 1839080
    | 6 => 459770
    | 7 => 919540
    | 8 => 919540
    | 9 => 459770
    | _ => 0
  | 4 => match j with
    | 5 => 1839080
    | 6 => 459770
    | 7 => 919540
    | 8 => 919540
    | 9 => 459770
    | _ => 0
  | 5 => match j with
    | 5 => 1034483
    | 6 => 229885
    | 7 => 459770
    | 8 => 459770
    | 9 => 229885
    | _ => 0
  | 6 => match j with
    | 6 => 1034483
    | 7 => 1839080
    | 8 => 1839080
    | 9 => 229885
    | _ => 0
  | 7 => match j with
    | 8 => 3678161
    | 9 => 1839080
    | _ => 0
  | 8 => match j with
    | 9 => 1839080
    | _ => 0
  | 9 => match j with
    | 9 => 1034483
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P4 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10082 : checkList 10 csP10082 wtP10082 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P4 C4` of degree 10. -/
def csP10083 : List Comp := [Comp.path 2, Comp.path 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10083 (i j : ℕ) : ℕ :=
  match i with
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10083 : checkList 10 csP10083 wtP10083 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C4 C4` of degree 10. -/
def csP10084 : List Comp := [Comp.path 2, Comp.cycle 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10084 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 4210526
    | 2 => 526316
    | 3 => 526316
    | 4 => 526316
    | 5 => 526316
    | 6 => 526316
    | 7 => 526316
    | 8 => 526316
    | 9 => 526316
    | _ => 0
  | 1 => match j with
    | 2 => 526316
    | 3 => 526316
    | 4 => 526316
    | 5 => 526316
    | 6 => 526316
    | 7 => 526316
    | 8 => 526316
    | 9 => 526316
    | _ => 0
  | 2 => match j with
    | 3 => 2631579
    | 4 => 2631579
    | 5 => 2631579
    | _ => 0
  | 3 => match j with
    | 4 => 2631579
    | 5 => 2631579
    | _ => 0
  | 4 => match j with
    | 5 => 2631579
    | _ => 0
  | 6 => match j with
    | 7 => 2631579
    | 8 => 2631579
    | 9 => 2631579
    | _ => 0
  | 7 => match j with
    | 8 => 2631579
    | 9 => 2631579
    | _ => 0
  | 8 => match j with
    | 9 => 2631579
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 C4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10084 : checkList 10 csP10084 wtP10084 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P8` of degree 10. -/
def csP10085 : List Comp := [Comp.path 2, Comp.path 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10085 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 714286
    | 4 => 714286
    | _ => 0
  | 3 => match j with
    | 4 => 1428571
    | 5 => 714286
    | 6 => 714286
    | _ => 0
  | 4 => match j with
    | 5 => 1428571
    | 6 => 1428571
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | 7 => 1428571
    | 8 => 714286
    | _ => 0
  | 6 => match j with
    | 7 => 1428571
    | 8 => 714286
    | _ => 0
  | 7 => match j with
    | 8 => 1428571
    | 9 => 714286
    | _ => 0
  | 8 => match j with
    | 9 => 714286
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10085 : checkList 10 csP10085 wtP10085 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
