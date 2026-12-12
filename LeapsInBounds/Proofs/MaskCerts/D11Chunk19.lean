module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `C5 P6` of degree 11. -/
def csP11152 : List Comp := [Comp.cycle 5, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11152 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 5000000
    | 2 => 5000000
    | 3 => 5000000
    | 4 => 5000000
    | _ => 0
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

/- The reflected certificate of `C5 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11152 : checkList 11 csP11152 wtP11152 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C5 C6` of degree 11. -/
def csP11153 : List Comp := [Comp.cycle 5, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11153 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 5000000
    | 7 => 5000000
    | 9 => 5000000
    | 10 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 10 => 5000000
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
    | _ => 0
  | _ => 0

/- The reflected certificate of `C5 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11153 : checkList 11 csP11153 wtP11153 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P11` of degree 11. -/
def csP11154 : List Comp := [Comp.path 11]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11154 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 1125541
    | 2 => 937951
    | _ => 0
  | 1 => match j with
    | 2 => 1255411
    | 3 => 404040
    | 4 => 360750
    | 5 => 404040
    | 6 => 360750
    | 7 => 447330
    | 8 => 173160
    | 9 => 86580
    | _ => 0
  | 2 => match j with
    | 3 => 649351
    | 4 => 447330
    | 5 => 144300
    | 8 => 57720
    | 9 => 173160
    | _ => 0
  | 3 => match j with
    | 4 => 1053391
    | 5 => 519481
    | 9 => 447330
    | _ => 0
  | 4 => match j with
    | 5 => 1125541
    | 6 => 808081
    | 9 => 360750
    | _ => 0
  | 5 => match j with
    | 6 => 1125541
    | 7 => 519481
    | 8 => 144300
    | 9 => 404040
    | _ => 0
  | 6 => match j with
    | 7 => 1053391
    | 8 => 447330
    | 9 => 360750
    | _ => 0
  | 7 => match j with
    | 8 => 649351
    | 9 => 404040
    | _ => 0
  | 8 => match j with
    | 9 => 1255411
    | 10 => 937951
    | _ => 0
  | 9 => match j with
    | 10 => 1125541
    | _ => 0
  | _ => 0

/- The reflected certificate of `P11`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11154 : checkList 11 csP11154 wtP11154 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C11` of degree 11. -/
def csP11155 : List Comp := [Comp.cycle 11]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11155 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 6250000
    | 2 => 3750000
    | 9 => 3750000
    | 10 => 6250000
    | _ => 0
  | 1 => match j with
    | 2 => 6250000
    | 3 => 3750000
    | 10 => 3750000
    | _ => 0
  | 2 => match j with
    | 3 => 6250000
    | 4 => 3750000
    | _ => 0
  | 3 => match j with
    | 4 => 6250000
    | 5 => 3750000
    | _ => 0
  | 4 => match j with
    | 5 => 6250000
    | 6 => 3750000
    | _ => 0
  | 5 => match j with
    | 6 => 6250000
    | 7 => 3750000
    | _ => 0
  | 6 => match j with
    | 7 => 6250000
    | 8 => 3750000
    | _ => 0
  | 7 => match j with
    | 8 => 6250000
    | 9 => 3750000
    | _ => 0
  | 8 => match j with
    | 9 => 6250000
    | 10 => 3750000
    | _ => 0
  | 9 => match j with
    | 10 => 6250000
    | _ => 0
  | _ => 0

/- The reflected certificate of `C11`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11155 : checkList 11 csP11155 wtP11155 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
