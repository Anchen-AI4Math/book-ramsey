module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P1 P1 P1 P1` of degree 11. -/
def csP11000 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11000 (i j : ℕ) : ℕ :=
  0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P1 P1 P1 P1 P1`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11000 : checkList 11 csP11000 wtP11000 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P1 P1 P2` of degree 11. -/
def csP11001 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11001 (i j : ℕ) : ℕ :=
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
  | 6 => match j with
    | 6 => 10000000
    | _ => 0
  | 7 => match j with
    | 7 => 10000000
    | _ => 0
  | 8 => match j with
    | 8 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P1 P1 P1 P2`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11001 : checkList 11 csP11001 wtP11001 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P1 P3` of degree 11. -/
def csP11002 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11002 (i j : ℕ) : ℕ :=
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
  | 6 => match j with
    | 6 => 10000000
    | _ => 0
  | 7 => match j with
    | 7 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P1 P1 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11002 : checkList 11 csP11002 wtP11002 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P1 C3` of degree 11. -/
def csP11003 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11003 (i j : ℕ) : ℕ :=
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
  | 6 => match j with
    | 6 => 10000000
    | _ => 0
  | 7 => match j with
    | 7 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P1 P1 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11003 : checkList 11 csP11003 wtP11003 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P2 P2` of degree 11. -/
def csP11004 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11004 (i j : ℕ) : ℕ :=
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
  | 6 => match j with
    | 6 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P1 P2 P2`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11004 : checkList 11 csP11004 wtP11004 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P4` of degree 11. -/
def csP11005 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11005 (i j : ℕ) : ℕ :=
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
  | 6 => match j with
    | 6 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P1 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11005 : checkList 11 csP11005 wtP11005 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 C4` of degree 11. -/
def csP11006 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11006 (i j : ℕ) : ℕ :=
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
  | 6 => match j with
    | 6 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P1 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11006 : checkList 11 csP11006 wtP11006 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P2 P3` of degree 11. -/
def csP11007 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11007 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P2 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11007 : checkList 11 csP11007 wtP11007 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
