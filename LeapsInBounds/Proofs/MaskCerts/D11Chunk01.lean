module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P2 C3` of degree 11. -/
def csP11008 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11008 (i j : ℕ) : ℕ :=
  match i with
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

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P2 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11008 : checkList 11 csP11008 wtP11008 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P5` of degree 11. -/
def csP11009 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11009 (i j : ℕ) : ℕ :=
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
  | 5 => match j with
    | 5 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11009 : checkList 11 csP11009 wtP11009 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 C5` of degree 11. -/
def csP11010 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11010 (i j : ℕ) : ℕ :=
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
  | 5 => match j with
    | 5 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11010 : checkList 11 csP11010 wtP11010 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P2 P2 P2` of degree 11. -/
def csP11011 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11011 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 6000000
    | 7 => 4000000
    | 8 => 4000000
    | 9 => 4000000
    | 10 => 4000000
    | _ => 0
  | 6 => match j with
    | 7 => 4000000
    | 8 => 4000000
    | 9 => 4000000
    | 10 => 4000000
    | _ => 0
  | 7 => match j with
    | 8 => 6000000
    | 9 => 4000000
    | 10 => 4000000
    | _ => 0
  | 8 => match j with
    | 9 => 4000000
    | 10 => 4000000
    | _ => 0
  | 9 => match j with
    | 10 => 6000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P2 P2 P2`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11011 : checkList 11 csP11011 wtP11011 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P2 P4` of degree 11. -/
def csP11012 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11012 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 4000000
    | 5 => 2000000
    | 6 => 2000000
    | _ => 0
  | 1 => match j with
    | 1 => 4000000
    | 5 => 2000000
    | 6 => 2000000
    | _ => 0
  | 2 => match j with
    | 2 => 4000000
    | 5 => 2000000
    | 6 => 2000000
    | _ => 0
  | 3 => match j with
    | 3 => 4000000
    | 5 => 2000000
    | 6 => 2000000
    | _ => 0
  | 4 => match j with
    | 4 => 4000000
    | 5 => 2000000
    | 6 => 2000000
    | _ => 0
  | 5 => match j with
    | 6 => 4000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P2 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11012 : checkList 11 csP11012 wtP11012 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P2 C4` of degree 11. -/
def csP11013 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11013 (i j : ℕ) : ℕ :=
  match i with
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

/- The reflected certificate of `P1 P1 P1 P1 P1 P2 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11013 : checkList 11 csP11013 wtP11013 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P3 P3` of degree 11. -/
def csP11014 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11014 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P1 P1 P3 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11014 : checkList 11 csP11014 wtP11014 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P3 C3` of degree 11. -/
def csP11015 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11015 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 2500000
    | _ => 0
  | 1 => match j with
    | 1 => 2500000
    | _ => 0
  | 2 => match j with
    | 2 => 2500000
    | _ => 0
  | 3 => match j with
    | 3 => 2500000
    | _ => 0
  | 4 => match j with
    | 4 => 2500000
    | _ => 0
  | 5 => match j with
    | 6 => 3750000
    | 8 => 1250000
    | 9 => 1250000
    | 10 => 1250000
    | _ => 0
  | 6 => match j with
    | 7 => 3750000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | _ => 0
  | 7 => match j with
    | 8 => 1250000
    | 9 => 1250000
    | 10 => 1250000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11015 : checkList 11 csP11015 wtP11015 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
