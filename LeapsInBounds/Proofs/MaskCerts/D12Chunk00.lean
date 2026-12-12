module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P2 P2 P2 P2 P3` of degree 12. -/
def csP12106 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12106 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 8571429
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 2 => match j with
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 8571429
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 5 => match j with
    | 6 => 8571429
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 6 => match j with
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 7 => match j with
    | 8 => 8571429
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P2 P2 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12106 : checkList 12 csP12106 wtP12106 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 P2 P2 C3` of degree 12. -/
def csP12107 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12107 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 8571429
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 2 => match j with
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 8571429
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 5 => match j with
    | 6 => 8571429
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 6 => match j with
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 7 => match j with
    | 8 => 8571429
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P2 P2 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12107 : checkList 12 csP12107 wtP12107 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 P2 P5` of degree 12. -/
def csP12108 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12108 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 8000000
    | 3 => 2000000
    | 4 => 2000000
    | 5 => 2000000
    | 6 => 2000000
    | _ => 0
  | 2 => match j with
    | 3 => 2000000
    | 4 => 2000000
    | 5 => 2000000
    | 6 => 2000000
    | _ => 0
  | 3 => match j with
    | 4 => 8000000
    | 5 => 2000000
    | 6 => 2000000
    | _ => 0
  | 4 => match j with
    | 5 => 2000000
    | 6 => 2000000
    | _ => 0
  | 5 => match j with
    | 6 => 8000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P2 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12108 : checkList 12 csP12108 wtP12108 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 P2 C5` of degree 12. -/
def csP12109 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12109 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 8000000
    | 3 => 2000000
    | 4 => 2000000
    | 5 => 2000000
    | 6 => 2000000
    | _ => 0
  | 2 => match j with
    | 3 => 2000000
    | 4 => 2000000
    | 5 => 2000000
    | 6 => 2000000
    | _ => 0
  | 3 => match j with
    | 4 => 8000000
    | 5 => 2000000
    | 6 => 2000000
    | _ => 0
  | 4 => match j with
    | 5 => 2000000
    | 6 => 2000000
    | _ => 0
  | 5 => match j with
    | 6 => 8000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P2 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12109 : checkList 12 csP12109 wtP12109 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 P3 P4` of degree 12. -/
def csP12110 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12110 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 6666667
    | 3 => 3333333
    | 4 => 3333333
    | _ => 0
  | 2 => match j with
    | 3 => 3333333
    | 4 => 3333333
    | _ => 0
  | 3 => match j with
    | 4 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12110 : checkList 12 csP12110 wtP12110 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 P3 C4` of degree 12. -/
def csP12111 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12111 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 6666667
    | 3 => 3333333
    | 4 => 3333333
    | _ => 0
  | 2 => match j with
    | 3 => 3333333
    | 4 => 3333333
    | _ => 0
  | 3 => match j with
    | 4 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12111 : checkList 12 csP12111 wtP12111 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 C3 P4` of degree 12. -/
def csP12112 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12112 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 8571429
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | 2 => match j with
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 8571429
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 C3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12112 : checkList 12 csP12112 wtP12112 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 C3 C4` of degree 12. -/
def csP12113 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12113 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 8571429
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | 2 => match j with
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 8571429
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 C3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12113 : checkList 12 csP12113 wtP12113 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
