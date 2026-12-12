module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P4 P7` of degree 12. -/
def csP12146 : List Comp := [Comp.path 1, Comp.path 4, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12146 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 378549
    | 6 => 42061
    | 7 => 94637
    | 9 => 94637
    | 10 => 42061
    | _ => 0
  | 2 => match j with
    | 5 => 136698
    | 6 => 42061
    | 7 => 94637
    | 9 => 94637
    | 10 => 42061
    | 11 => 136698
    | _ => 0
  | 3 => match j with
    | 4 => 378549
    | 5 => 136698
    | 6 => 42061
    | 7 => 94637
    | 9 => 94637
    | 10 => 42061
    | 11 => 136698
    | _ => 0
  | 4 => match j with
    | 6 => 42061
    | 7 => 94637
    | 9 => 94637
    | 10 => 42061
    | _ => 0
  | 5 => match j with
    | 6 => 1430074
    | 7 => 1104101
    | _ => 0
  | 6 => match j with
    | 7 => 1840168
    | 8 => 1282860
    | 9 => 778128
    | 10 => 946372
    | _ => 0
  | 7 => match j with
    | 8 => 1198738
    | 9 => 630915
    | 10 => 778128
    | _ => 0
  | 8 => match j with
    | 9 => 1198738
    | 10 => 1282860
    | _ => 0
  | 9 => match j with
    | 10 => 1840168
    | 11 => 1104101
    | _ => 0
  | 10 => match j with
    | 11 => 1430074
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P4 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12146 : checkList 12 csP12146 wtP12146 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P4 C7` of degree 12. -/
def csP12147 : List Comp := [Comp.path 1, Comp.path 4, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12147 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 714286
    | _ => 0
  | 2 => match j with
    | 3 => 4285714
    | 5 => 714286
    | 6 => 714286
    | 7 => 714286
    | 8 => 714286
    | 9 => 714286
    | 10 => 714286
    | 11 => 714286
    | _ => 0
  | 3 => match j with
    | 4 => 714286
    | 5 => 714286
    | 6 => 714286
    | 7 => 714286
    | 8 => 714286
    | 9 => 714286
    | 10 => 714286
    | 11 => 714286
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | 7 => 1428571
    | 10 => 1428571
    | 11 => 2857143
    | _ => 0
  | 6 => match j with
    | 7 => 2857143
    | 8 => 1428571
    | 11 => 1428571
    | _ => 0
  | 7 => match j with
    | 8 => 2857143
    | 9 => 1428571
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | 10 => 1428571
    | _ => 0
  | 9 => match j with
    | 10 => 2857143
    | 11 => 1428571
    | _ => 0
  | 10 => match j with
    | 11 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P4 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12147 : checkList 12 csP12147 wtP12147 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C4 P7` of degree 12. -/
def csP12148 : List Comp := [Comp.path 1, Comp.cycle 4, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12148 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 5000000
    | 3 => 5000000
    | 4 => 5000000
    | _ => 0
  | 2 => match j with
    | 3 => 5000000
    | 4 => 5000000
    | _ => 0
  | 3 => match j with
    | 4 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C4 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12148 : checkList 12 csP12148 wtP12148 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C4 C7` of degree 12. -/
def csP12149 : List Comp := [Comp.path 1, Comp.cycle 4, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12149 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 5000000
    | 7 => 5000000
    | 10 => 5000000
    | 11 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 11 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | 10 => 5000000
    | _ => 0
  | 9 => match j with
    | 10 => 5000000
    | 11 => 5000000
    | _ => 0
  | 10 => match j with
    | 11 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C4 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12149 : checkList 12 csP12149 wtP12149 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P5 P6` of degree 12. -/
def csP12150 : List Comp := [Comp.path 1, Comp.path 5, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12150 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 2000000
    | 3 => 2000000
    | _ => 0
  | 2 => match j with
    | 3 => 2000000
    | 4 => 4000000
    | _ => 0
  | 3 => match j with
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 4 => match j with
    | 5 => 2000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P5 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12150 : checkList 12 csP12150 wtP12150 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P5 C6` of degree 12. -/
def csP12151 : List Comp := [Comp.path 1, Comp.path 5, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12151 (i j : ℕ) : ℕ :=
  match i with
  | 6 => match j with
    | 7 => 4545455
    | 8 => 3636364
    | 9 => 1818182
    | 10 => 3636364
    | 11 => 4545455
    | _ => 0
  | 7 => match j with
    | 8 => 4545455
    | 9 => 3636364
    | 10 => 1818182
    | 11 => 3636364
    | _ => 0
  | 8 => match j with
    | 9 => 4545455
    | 10 => 3636364
    | 11 => 1818182
    | _ => 0
  | 9 => match j with
    | 10 => 4545455
    | 11 => 3636364
    | _ => 0
  | 10 => match j with
    | 11 => 4545455
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P5 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12151 : checkList 12 csP12151 wtP12151 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C5 P6` of degree 12. -/
def csP12152 : List Comp := [Comp.path 1, Comp.cycle 5, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12152 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 7142857
    | 3 => 2857143
    | 4 => 2857143
    | 5 => 7142857
    | _ => 0
  | 2 => match j with
    | 3 => 7142857
    | 4 => 2857143
    | 5 => 2857143
    | _ => 0
  | 3 => match j with
    | 4 => 7142857
    | 5 => 2857143
    | _ => 0
  | 4 => match j with
    | 5 => 7142857
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C5 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12152 : checkList 12 csP12152 wtP12152 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C5 C6` of degree 12. -/
def csP12153 : List Comp := [Comp.path 1, Comp.cycle 5, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12153 (i j : ℕ) : ℕ :=
  match i with
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 10 => 5000000
    | 11 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | 11 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | 10 => 5000000
    | _ => 0
  | 9 => match j with
    | 10 => 5000000
    | 11 => 5000000
    | _ => 0
  | 10 => match j with
    | 11 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C5 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12153 : checkList 12 csP12153 wtP12153 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
