module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P3 C8` of degree 12. -/
def csP12138 : List Comp := [Comp.path 1, Comp.path 3, Comp.cycle 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12138 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 6363636
    | 6 => 3636364
    | 10 => 3636364
    | 11 => 6363636
    | _ => 0
  | 5 => match j with
    | 6 => 6363636
    | 7 => 3636364
    | 11 => 3636364
    | _ => 0
  | 6 => match j with
    | 7 => 6363636
    | 8 => 3636364
    | _ => 0
  | 7 => match j with
    | 8 => 6363636
    | 9 => 3636364
    | _ => 0
  | 8 => match j with
    | 9 => 6363636
    | 10 => 3636364
    | _ => 0
  | 9 => match j with
    | 10 => 6363636
    | 11 => 3636364
    | _ => 0
  | 10 => match j with
    | 11 => 6363636
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 C8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12138 : checkList 12 csP12138 wtP12138 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C3 C3 P5` of degree 12. -/
def csP12139 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.cycle 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12139 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 4 => 10000000
    | 5 => 10000000
    | 6 => 10000000
    | _ => 0
  | 2 => match j with
    | 4 => 10000000
    | 5 => 10000000
    | 6 => 10000000
    | _ => 0
  | 3 => match j with
    | 4 => 10000000
    | 5 => 10000000
    | 6 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C3 C3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12139 : checkList 12 csP12139 wtP12139 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C3 C3 C5` of degree 12. -/
def csP12140 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.cycle 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12140 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 4 => 10000000
    | 5 => 10000000
    | 6 => 10000000
    | _ => 0
  | 2 => match j with
    | 4 => 10000000
    | 5 => 10000000
    | 6 => 10000000
    | _ => 0
  | 3 => match j with
    | 4 => 10000000
    | 5 => 10000000
    | 6 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C3 C3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12140 : checkList 12 csP12140 wtP12140 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C3 P4 P4` of degree 12. -/
def csP12141 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.path 4, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12141 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 4 => 2000000
    | 5 => 2000000
    | 6 => 2000000
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | 10 => 2000000
    | 11 => 2000000
    | _ => 0
  | 2 => match j with
    | 4 => 2000000
    | 5 => 2000000
    | 6 => 2000000
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | 10 => 2000000
    | 11 => 2000000
    | _ => 0
  | 3 => match j with
    | 4 => 2000000
    | 5 => 2000000
    | 6 => 2000000
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | 10 => 2000000
    | 11 => 2000000
    | _ => 0
  | 4 => match j with
    | 5 => 6000000
    | _ => 0
  | 6 => match j with
    | 7 => 6000000
    | _ => 0
  | 8 => match j with
    | 9 => 6000000
    | _ => 0
  | 10 => match j with
    | 11 => 6000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C3 P4 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12141 : checkList 12 csP12141 wtP12141 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C3 P4 C4` of degree 12. -/
def csP12142 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.path 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12142 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | 11 => 1428571
    | _ => 0
  | 2 => match j with
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | 11 => 1428571
    | _ => 0
  | 3 => match j with
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | 11 => 1428571
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | 10 => 5714286
    | 11 => 2857143
    | _ => 0
  | 9 => match j with
    | 10 => 2857143
    | 11 => 5714286
    | _ => 0
  | 10 => match j with
    | 11 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C3 P4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12142 : checkList 12 csP12142 wtP12142 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C3 C4 C4` of degree 12. -/
def csP12143 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.cycle 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12143 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | 11 => 1428571
    | _ => 0
  | 2 => match j with
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | 11 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | 11 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 2857143
    | 6 => 5714286
    | 7 => 2857143
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | 7 => 5714286
    | _ => 0
  | 6 => match j with
    | 7 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | 10 => 5714286
    | 11 => 2857143
    | _ => 0
  | 9 => match j with
    | 10 => 2857143
    | 11 => 5714286
    | _ => 0
  | 10 => match j with
    | 11 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C3 C4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12143 : checkList 12 csP12143 wtP12143 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C3 P8` of degree 12. -/
def csP12144 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.path 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12144 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 4 => 2500000
    | 5 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 2 => match j with
    | 4 => 2500000
    | 5 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 3 => match j with
    | 4 => 2500000
    | 5 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 4 => match j with
    | 5 => 5000000
    | _ => 0
  | 10 => match j with
    | 11 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C3 P8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12144 : checkList 12 csP12144 wtP12144 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C3 C8` of degree 12. -/
def csP12145 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.cycle 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12145 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 4 => 2000000
    | 5 => 2000000
    | 6 => 2000000
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | 10 => 2000000
    | 11 => 2000000
    | _ => 0
  | 2 => match j with
    | 4 => 2000000
    | 5 => 2000000
    | 6 => 2000000
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | 10 => 2000000
    | 11 => 2000000
    | _ => 0
  | 3 => match j with
    | 4 => 2000000
    | 5 => 2000000
    | 6 => 2000000
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | 10 => 2000000
    | 11 => 2000000
    | _ => 0
  | 4 => match j with
    | 5 => 4000000
    | 6 => 4000000
    | 10 => 4000000
    | 11 => 4000000
    | _ => 0
  | 5 => match j with
    | 6 => 4000000
    | 7 => 4000000
    | 11 => 4000000
    | _ => 0
  | 6 => match j with
    | 7 => 4000000
    | 8 => 4000000
    | _ => 0
  | 7 => match j with
    | 8 => 4000000
    | 9 => 4000000
    | _ => 0
  | 8 => match j with
    | 9 => 4000000
    | 10 => 4000000
    | _ => 0
  | 9 => match j with
    | 10 => 4000000
    | 11 => 4000000
    | _ => 0
  | 10 => match j with
    | 11 => 4000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C3 C8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12145 : checkList 12 csP12145 wtP12145 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
