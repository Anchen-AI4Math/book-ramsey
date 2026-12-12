module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P1 P2 P2 P5` of degree 11. -/
def csP11048 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11048 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 6666667
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 3 => match j with
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 4 => match j with
    | 5 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 P2 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11048 : checkList 11 csP11048 wtP11048 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 P2 C5` of degree 11. -/
def csP11049 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11049 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 6666667
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 3 => match j with
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 4 => match j with
    | 5 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 P2 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11049 : checkList 11 csP11049 wtP11049 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 P3 P4` of degree 11. -/
def csP11050 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11050 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 2500000
    | 5 => 2500000
    | _ => 0
  | 3 => match j with
    | 5 => 2500000
    | _ => 0
  | 4 => match j with
    | 5 => 2500000
    | 6 => 2500000
    | _ => 0
  | 5 => match j with
    | 6 => 2500000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 P3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11050 : checkList 11 csP11050 wtP11050 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 P3 C4` of degree 11. -/
def csP11051 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11051 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 2 => 1250000
    | 3 => 1250000
    | _ => 0
  | 1 => match j with
    | 2 => 1250000
    | 3 => 1250000
    | _ => 0
  | 4 => match j with
    | 5 => 1250000
    | 6 => 2500000
    | _ => 0
  | 5 => match j with
    | 6 => 1250000
    | _ => 0
  | 7 => match j with
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | _ => 0
  | 8 => match j with
    | 9 => 2500000
    | 10 => 2500000
    | _ => 0
  | 9 => match j with
    | 10 => 2500000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 P3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11051 : checkList 11 csP11051 wtP11051 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 C3 P4` of degree 11. -/
def csP11052 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11052 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 8571429
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 C3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11052 : checkList 11 csP11052 wtP11052 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 C3 C4` of degree 11. -/
def csP11053 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11053 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 7 => 2727273
    | 8 => 2727273
    | 9 => 2727273
    | 10 => 2727273
    | _ => 0
  | 5 => match j with
    | 7 => 2727273
    | 8 => 2727273
    | 9 => 2727273
    | 10 => 2727273
    | _ => 0
  | 6 => match j with
    | 7 => 2727273
    | 8 => 2727273
    | 9 => 2727273
    | 10 => 2727273
    | _ => 0
  | 7 => match j with
    | 8 => 3636364
    | 9 => 3636364
    | 10 => 3636364
    | _ => 0
  | 8 => match j with
    | 9 => 3636364
    | 10 => 3636364
    | _ => 0
  | 9 => match j with
    | 10 => 3636364
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 C3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11053 : checkList 11 csP11053 wtP11053 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 P7` of degree 11. -/
def csP11054 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11054 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 495356
    | 4 => 216718
    | 6 => 61920
    | 8 => 61920
    | 10 => 216718
    | _ => 0
  | 3 => match j with
    | 4 => 216718
    | 6 => 61920
    | 8 => 61920
    | 10 => 216718
    | _ => 0
  | 4 => match j with
    | 5 => 959752
    | 6 => 866873
    | _ => 0
  | 5 => match j with
    | 6 => 1547988
    | 7 => 1455108
    | 8 => 712074
    | 9 => 619195
    | _ => 0
  | 6 => match j with
    | 7 => 1702786
    | 8 => 1362229
    | 9 => 712074
    | _ => 0
  | 7 => match j with
    | 8 => 1702786
    | 9 => 1455108
    | _ => 0
  | 8 => match j with
    | 9 => 1547988
    | 10 => 866873
    | _ => 0
  | 9 => match j with
    | 10 => 959752
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11054 : checkList 11 csP11054 wtP11054 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 C7` of degree 11. -/
def csP11055 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11055 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 6000000
    | 6 => 4000000
    | 9 => 4000000
    | 10 => 6000000
    | _ => 0
  | 5 => match j with
    | 6 => 6000000
    | 7 => 4000000
    | 10 => 4000000
    | _ => 0
  | 6 => match j with
    | 7 => 6000000
    | 8 => 4000000
    | _ => 0
  | 7 => match j with
    | 8 => 6000000
    | 9 => 4000000
    | _ => 0
  | 8 => match j with
    | 9 => 6000000
    | 10 => 4000000
    | _ => 0
  | 9 => match j with
    | 10 => 6000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11055 : checkList 11 csP11055 wtP11055 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
