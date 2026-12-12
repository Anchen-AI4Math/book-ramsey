module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `C5 C5` of degree 10. -/
def csP10103 : List Comp := [Comp.cycle 5, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10103 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `C5 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10103 : checkList 10 csP10103 wtP10103 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P10` of degree 10. -/
def csP10104 : List Comp := [Comp.path 10]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10104 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 843373
    | 2 => 843373
    | _ => 0
  | 1 => match j with
    | 2 => 1204819
    | 3 => 481928
    | 4 => 361446
    | 5 => 361446
    | 6 => 240964
    | 7 => 120482
    | 8 => 240964
    | _ => 0
  | 2 => match j with
    | 3 => 843373
    | 4 => 602410
    | 5 => 240964
    | 8 => 120482
    | _ => 0
  | 3 => match j with
    | 4 => 1325301
    | 5 => 963855
    | 6 => 120482
    | 8 => 240964
    | _ => 0
  | 4 => match j with
    | 5 => 1566265
    | 6 => 963855
    | 7 => 240964
    | 8 => 361446
    | _ => 0
  | 5 => match j with
    | 6 => 1325301
    | 7 => 602410
    | 8 => 361446
    | _ => 0
  | 6 => match j with
    | 7 => 843373
    | 8 => 481928
    | _ => 0
  | 7 => match j with
    | 8 => 1204819
    | 9 => 843373
    | _ => 0
  | 8 => match j with
    | 9 => 843373
    | _ => 0
  | _ => 0

/- The reflected certificate of `P10`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10104 : checkList 10 csP10104 wtP10104 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
