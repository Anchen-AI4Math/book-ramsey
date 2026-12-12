module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P2 P3 C6` of degree 11. -/
def csP11120 : List Comp := [Comp.path 2, Comp.path 3, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11120 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P2 P3 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11120 : checkList 11 csP11120 wtP11120 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C3 C3 C3` of degree 11. -/
def csP11121 : List Comp := [Comp.path 2, Comp.cycle 3, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11121 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | _ => 0
  | 3 => match j with
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | _ => 0
  | 4 => match j with
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | _ => 0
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

/- The reflected certificate of `P2 C3 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11121 : checkList 11 csP11121 wtP11121 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C3 P6` of degree 11. -/
def csP11122 : List Comp := [Comp.path 2, Comp.cycle 3, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11122 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 8571429
    | 2 => 1428571
    | 3 => 1428571
    | 4 => 1428571
    | _ => 0
  | 1 => match j with
    | 2 => 1428571
    | 3 => 1428571
    | 4 => 1428571
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 C3 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11122 : checkList 11 csP11122 wtP11122 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C3 C6` of degree 11. -/
def csP11123 : List Comp := [Comp.path 2, Comp.cycle 3, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11123 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 8000000
    | 2 => 2000000
    | 3 => 2000000
    | 4 => 2000000
    | _ => 0
  | 1 => match j with
    | 2 => 2000000
    | 3 => 2000000
    | 4 => 2000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 C3 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11123 : checkList 11 csP11123 wtP11123 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P4 P5` of degree 11. -/
def csP11124 : List Comp := [Comp.path 2, Comp.path 4, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11124 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 631277
    | 3 => 208034
    | 4 => 208034
    | 6 => 57389
    | 7 => 157819
    | 9 => 157819
    | 10 => 57389
    | _ => 0
  | 1 => match j with
    | 3 => 208034
    | 4 => 208034
    | 6 => 57389
    | 7 => 157819
    | 9 => 157819
    | 10 => 57389
    | _ => 0
  | 2 => match j with
    | 3 => 846485
    | 4 => 738881
    | 5 => 480631
    | _ => 0
  | 3 => match j with
    | 4 => 1362984
    | 5 => 738881
    | 7 => 552367
    | 8 => 344333
    | 9 => 552367
    | _ => 0
  | 4 => match j with
    | 5 => 846485
    | 7 => 552367
    | 8 => 344333
    | 9 => 552367
    | _ => 0
  | 6 => match j with
    | 7 => 1441894
    | 8 => 1018651
    | _ => 0
  | 7 => match j with
    | 8 => 1190818
    | 9 => 968436
    | _ => 0
  | 8 => match j with
    | 9 => 1190818
    | 10 => 1018651
    | _ => 0
  | 9 => match j with
    | 10 => 1441894
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P4 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11124 : checkList 11 csP11124 wtP11124 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P4 C5` of degree 11. -/
def csP11125 : List Comp := [Comp.path 2, Comp.path 4, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11125 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P2 P4 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11125 : checkList 11 csP11125 wtP11125 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C4 P5` of degree 11. -/
def csP11126 : List Comp := [Comp.path 2, Comp.cycle 4, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11126 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 5000000
    | 4 => 5000000
    | 5 => 5000000
    | _ => 0
  | 3 => match j with
    | 4 => 5000000
    | 5 => 5000000
    | _ => 0
  | 4 => match j with
    | 5 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 C4 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11126 : checkList 11 csP11126 wtP11126 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C4 C5` of degree 11. -/
def csP11127 : List Comp := [Comp.path 2, Comp.cycle 4, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11127 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P2 C4 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11127 : checkList 11 csP11127 wtP11127 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
