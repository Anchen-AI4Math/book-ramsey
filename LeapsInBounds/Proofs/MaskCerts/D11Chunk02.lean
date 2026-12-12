module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P1 P1 P1 P1 C3 C3` of degree 11. -/
def csP11016 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11016 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P1 P1 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11016 : checkList 11 csP11016 wtP11016 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P6` of degree 11. -/
def csP11017 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11017 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 10000000
    | _ => 0
  | 1 => match j with
    | 1 => 10000000
    | _ => 0
  | 2 => match j with
    | 2 => 10000000
    | _ => 0
  | 3 => match j with
    | 3 => 10000000
    | _ => 0
  | 4 => match j with
    | 4 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11017 : checkList 11 csP11017 wtP11017 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 C6` of degree 11. -/
def csP11018 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11018 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 4000000
    | 7 => 4000000
    | 8 => 2000000
    | 9 => 4000000
    | 10 => 4000000
    | _ => 0
  | 6 => match j with
    | 7 => 4000000
    | 8 => 4000000
    | 9 => 2000000
    | 10 => 4000000
    | _ => 0
  | 7 => match j with
    | 8 => 4000000
    | 9 => 4000000
    | 10 => 2000000
    | _ => 0
  | 8 => match j with
    | 9 => 4000000
    | 10 => 4000000
    | _ => 0
  | 9 => match j with
    | 10 => 4000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11018 : checkList 11 csP11018 wtP11018 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P2 P2 P3` of degree 11. -/
def csP11019 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11019 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 2222222
    | 6 => 2222222
    | 7 => 2222222
    | 9 => 1111111
    | _ => 0
  | 5 => match j with
    | 6 => 2222222
    | 7 => 2222222
    | 9 => 1111111
    | _ => 0
  | 6 => match j with
    | 7 => 2222222
    | 9 => 1111111
    | _ => 0
  | 7 => match j with
    | 9 => 1111111
    | _ => 0
  | 8 => match j with
    | 9 => 2222222
    | 10 => 2222222
    | _ => 0
  | 9 => match j with
    | 10 => 2222222
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P2 P2 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11019 : checkList 11 csP11019 wtP11019 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P2 P2 C3` of degree 11. -/
def csP11020 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11020 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 8571429
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 5 => match j with
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 6 => match j with
    | 7 => 8571429
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 7 => match j with
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P2 P2 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11020 : checkList 11 csP11020 wtP11020 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P2 P5` of degree 11. -/
def csP11021 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11021 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 1 => match j with
    | 1 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 2 => match j with
    | 2 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 3 => match j with
    | 3 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 4 => match j with
    | 5 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P2 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11021 : checkList 11 csP11021 wtP11021 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P2 C5` of degree 11. -/
def csP11022 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11022 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P1 P2 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11022 : checkList 11 csP11022 wtP11022 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P3 P4` of degree 11. -/
def csP11023 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11023 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 2857143
    | 6 => 2857143
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 7 => match j with
    | 8 => 1428571
    | _ => 0
  | 9 => match j with
    | 10 => 1428571
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11023 : checkList 11 csP11023 wtP11023 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
