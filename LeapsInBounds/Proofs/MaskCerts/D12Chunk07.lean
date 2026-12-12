module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P2 P2 P2 P6` of degree 12. -/
def csP12162 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12162 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 8571429
    | 2 => 1428571
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | 1 => match j with
    | 2 => 1428571
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | 2 => match j with
    | 3 => 8571429
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 8571429
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P2 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12162 : checkList 12 csP12162 wtP12162 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P2 C6` of degree 12. -/
def csP12163 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12163 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 6956522
    | 2 => 869565
    | 3 => 869565
    | 4 => 869565
    | 5 => 869565
    | 6 => 434783
    | 7 => 434783
    | 8 => 434783
    | 9 => 434783
    | 10 => 434783
    | 11 => 434783
    | _ => 0
  | 1 => match j with
    | 2 => 869565
    | 3 => 869565
    | 4 => 869565
    | 5 => 869565
    | 6 => 434783
    | 7 => 434783
    | 8 => 434783
    | 9 => 434783
    | 10 => 434783
    | 11 => 434783
    | _ => 0
  | 2 => match j with
    | 3 => 6956522
    | 4 => 869565
    | 5 => 869565
    | 6 => 434783
    | 7 => 434783
    | 8 => 434783
    | 9 => 434783
    | 10 => 434783
    | 11 => 434783
    | _ => 0
  | 3 => match j with
    | 4 => 869565
    | 5 => 869565
    | 6 => 434783
    | 7 => 434783
    | 8 => 434783
    | 9 => 434783
    | 10 => 434783
    | 11 => 434783
    | _ => 0
  | 4 => match j with
    | 5 => 6956522
    | 6 => 434783
    | 7 => 434783
    | 8 => 434783
    | 9 => 434783
    | 10 => 434783
    | 11 => 434783
    | _ => 0
  | 5 => match j with
    | 6 => 434783
    | 7 => 434783
    | 8 => 434783
    | 9 => 434783
    | 10 => 434783
    | 11 => 434783
    | _ => 0
  | 6 => match j with
    | 7 => 1739130
    | 11 => 1739130
    | _ => 0
  | 7 => match j with
    | 8 => 1739130
    | _ => 0
  | 8 => match j with
    | 9 => 1739130
    | _ => 0
  | 9 => match j with
    | 10 => 1739130
    | _ => 0
  | 10 => match j with
    | 11 => 1739130
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P2 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12163 : checkList 12 csP12163 wtP12163 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P3 P5` of degree 12. -/
def csP12164 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12164 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 4444444
    | 2 => 1111111
    | 3 => 1111111
    | 5 => 555556
    | 7 => 833333
    | 8 => 833333
    | 10 => 833333
    | 11 => 833333
    | _ => 0
  | 1 => match j with
    | 2 => 1111111
    | 3 => 1111111
    | 5 => 555556
    | 7 => 833333
    | 8 => 833333
    | 10 => 833333
    | 11 => 833333
    | _ => 0
  | 2 => match j with
    | 3 => 4444444
    | 5 => 555556
    | 7 => 833333
    | 8 => 833333
    | 10 => 833333
    | 11 => 833333
    | _ => 0
  | 3 => match j with
    | 5 => 555556
    | 7 => 833333
    | 8 => 833333
    | 10 => 833333
    | 11 => 833333
    | _ => 0
  | 4 => match j with
    | 5 => 1111111
    | _ => 0
  | 5 => match j with
    | 6 => 1111111
    | _ => 0
  | 7 => match j with
    | 8 => 1111111
    | _ => 0
  | 10 => match j with
    | 11 => 1111111
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12164 : checkList 12 csP12164 wtP12164 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P3 C5` of degree 12. -/
def csP12165 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12165 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 3272727
    | 7 => 1090909
    | 8 => 1090909
    | 9 => 1090909
    | 10 => 1090909
    | 11 => 1090909
    | _ => 0
  | 1 => match j with
    | 7 => 1090909
    | 8 => 1090909
    | 9 => 1090909
    | 10 => 1090909
    | 11 => 1090909
    | _ => 0
  | 2 => match j with
    | 3 => 3272727
    | 7 => 1090909
    | 8 => 1090909
    | 9 => 1090909
    | 10 => 1090909
    | 11 => 1090909
    | _ => 0
  | 3 => match j with
    | 7 => 1090909
    | 8 => 1090909
    | 9 => 1090909
    | 10 => 1090909
    | 11 => 1090909
    | _ => 0
  | 7 => match j with
    | 8 => 2545455
    | 9 => 3090909
    | 10 => 3090909
    | 11 => 2545455
    | _ => 0
  | 8 => match j with
    | 9 => 2545455
    | 10 => 3090909
    | 11 => 3090909
    | _ => 0
  | 9 => match j with
    | 10 => 2545455
    | 11 => 3090909
    | _ => 0
  | 10 => match j with
    | 11 => 2545455
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12165 : checkList 12 csP12165 wtP12165 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 C3 P5` of degree 12. -/
def csP12166 : List Comp := [Comp.path 2, Comp.path 2, Comp.cycle 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12166 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 8571429
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | _ => 0
  | 1 => match j with
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | _ => 0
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

/- The reflected certificate of `P2 P2 C3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12166 : checkList 12 csP12166 wtP12166 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 C3 C5` of degree 12. -/
def csP12167 : List Comp := [Comp.path 2, Comp.path 2, Comp.cycle 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12167 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 5 => match j with
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 6 => match j with
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 7 => match j with
    | 8 => 7500000
    | 11 => 7500000
    | _ => 0
  | 8 => match j with
    | 9 => 7500000
    | _ => 0
  | 9 => match j with
    | 10 => 7500000
    | _ => 0
  | 10 => match j with
    | 11 => 7500000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 C3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12167 : checkList 12 csP12167 wtP12167 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P4 P4` of degree 12. -/
def csP12168 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 4, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12168 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 3660131
    | 4 => 457516
    | 5 => 784314
    | 6 => 784314
    | 7 => 457516
    | 8 => 457516
    | 9 => 784314
    | 10 => 784314
    | 11 => 457516
    | _ => 0
  | 1 => match j with
    | 4 => 457516
    | 5 => 784314
    | 6 => 784314
    | 7 => 457516
    | 8 => 457516
    | 9 => 784314
    | 10 => 784314
    | 11 => 457516
    | _ => 0
  | 2 => match j with
    | 3 => 3660131
    | 4 => 457516
    | 5 => 784314
    | 6 => 784314
    | 7 => 457516
    | 8 => 457516
    | 9 => 784314
    | 10 => 784314
    | 11 => 457516
    | _ => 0
  | 3 => match j with
    | 4 => 457516
    | 5 => 784314
    | 6 => 784314
    | 7 => 457516
    | 8 => 457516
    | 9 => 784314
    | 10 => 784314
    | 11 => 457516
    | _ => 0
  | 4 => match j with
    | 5 => 2418301
    | 7 => 392157
    | 8 => 392157
    | 9 => 849673
    | 10 => 849673
    | 11 => 392157
    | _ => 0
  | 5 => match j with
    | 6 => 1437908
    | 8 => 849673
    | 11 => 849673
    | _ => 0
  | 6 => match j with
    | 7 => 2418301
    | 8 => 849673
    | 11 => 849673
    | _ => 0
  | 7 => match j with
    | 8 => 392157
    | 9 => 849673
    | 10 => 849673
    | 11 => 392157
    | _ => 0
  | 8 => match j with
    | 9 => 2418301
    | 11 => 392157
    | _ => 0
  | 9 => match j with
    | 10 => 1437908
    | _ => 0
  | 10 => match j with
    | 11 => 2418301
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P4 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12168 : checkList 12 csP12168 wtP12168 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P4 C4` of degree 12. -/
def csP12169 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12169 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 6666667
    | 2 => 3333333
    | 3 => 3333333
    | _ => 0
  | 1 => match j with
    | 2 => 3333333
    | 3 => 3333333
    | _ => 0
  | 2 => match j with
    | 3 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12169 : checkList 12 csP12169 wtP12169 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
