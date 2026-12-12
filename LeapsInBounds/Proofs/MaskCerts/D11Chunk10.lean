module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P2 C3 P5` of degree 11. -/
def csP11080 : List Comp := [Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11080 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 8571429
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | 2 => match j with
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 C3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11080 : checkList 11 csP11080 wtP11080 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 C3 C5` of degree 11. -/
def csP11081 : List Comp := [Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11081 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 6 => 2500000
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | _ => 0
  | 4 => match j with
    | 6 => 2500000
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | _ => 0
  | 5 => match j with
    | 6 => 2500000
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | _ => 0
  | 6 => match j with
    | 7 => 7500000
    | 10 => 7500000
    | _ => 0
  | 7 => match j with
    | 8 => 7500000
    | _ => 0
  | 8 => match j with
    | 9 => 7500000
    | _ => 0
  | 9 => match j with
    | 10 => 7500000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 C3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11081 : checkList 11 csP11081 wtP11081 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P4 P4` of degree 11. -/
def csP11082 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 4, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11082 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 2727273
    | 4 => 909091
    | 5 => 909091
    | 8 => 909091
    | 9 => 909091
    | _ => 0
  | 2 => match j with
    | 4 => 909091
    | 5 => 909091
    | 8 => 909091
    | 9 => 909091
    | _ => 0
  | 3 => match j with
    | 4 => 1515152
    | 5 => 1515152
    | _ => 0
  | 4 => match j with
    | 5 => 2727273
    | 6 => 1515152
    | 8 => 606061
    | 9 => 606061
    | _ => 0
  | 5 => match j with
    | 6 => 1515152
    | 8 => 606061
    | 9 => 606061
    | _ => 0
  | 7 => match j with
    | 8 => 1515152
    | 9 => 1515152
    | _ => 0
  | 8 => match j with
    | 9 => 2727273
    | 10 => 1515152
    | _ => 0
  | 9 => match j with
    | 10 => 1515152
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P4 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11082 : checkList 11 csP11082 wtP11082 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P4 C4` of degree 11. -/
def csP11083 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11083 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P2 P4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11083 : checkList 11 csP11083 wtP11083 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 C4 C4` of degree 11. -/
def csP11084 : List Comp := [Comp.path 1, Comp.path 2, Comp.cycle 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11084 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 3000000
    | 2 => 3000000
    | _ => 0
  | 3 => match j with
    | 4 => 4000000
    | 5 => 3000000
    | 6 => 4000000
    | _ => 0
  | 4 => match j with
    | 5 => 4000000
    | 6 => 3000000
    | _ => 0
  | 5 => match j with
    | 6 => 4000000
    | _ => 0
  | 7 => match j with
    | 8 => 4000000
    | 9 => 3000000
    | 10 => 4000000
    | _ => 0
  | 8 => match j with
    | 9 => 4000000
    | 10 => 3000000
    | _ => 0
  | 9 => match j with
    | 10 => 4000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 C4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11084 : checkList 11 csP11084 wtP11084 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P8` of degree 11. -/
def csP11085 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11085 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 322581
    | 2 => 322581
    | _ => 0
  | 1 => match j with
    | 2 => 1290323
    | 3 => 322581
    | 4 => 645161
    | 9 => 645161
    | 10 => 322581
    | _ => 0
  | 2 => match j with
    | 3 => 322581
    | 4 => 645161
    | 9 => 645161
    | 10 => 322581
    | _ => 0
  | 3 => match j with
    | 4 => 1290323
    | 5 => 967742
    | _ => 0
  | 4 => match j with
    | 5 => 1290323
    | 6 => 322581
    | 7 => 322581
    | 9 => 645161
    | _ => 0
  | 5 => match j with
    | 6 => 645161
    | 7 => 645161
    | _ => 0
  | 6 => match j with
    | 7 => 1290323
    | 8 => 645161
    | 9 => 322581
    | _ => 0
  | 7 => match j with
    | 8 => 645161
    | 9 => 322581
    | _ => 0
  | 8 => match j with
    | 9 => 1290323
    | 10 => 967742
    | _ => 0
  | 9 => match j with
    | 10 => 1290323
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11085 : checkList 11 csP11085 wtP11085 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 C8` of degree 11. -/
def csP11086 : List Comp := [Comp.path 1, Comp.path 2, Comp.cycle 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11086 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 87527
    | 4 => 87527
    | 5 => 87527
    | 6 => 87527
    | 7 => 87527
    | 8 => 87527
    | 9 => 87527
    | 10 => 87527
    | _ => 0
  | 1 => match j with
    | 2 => 3501094
    | 3 => 393873
    | 4 => 393873
    | 5 => 393873
    | 6 => 393873
    | 7 => 393873
    | 8 => 393873
    | 9 => 393873
    | 10 => 393873
    | _ => 0
  | 2 => match j with
    | 3 => 393873
    | 4 => 393873
    | 5 => 393873
    | 6 => 393873
    | 7 => 393873
    | 8 => 393873
    | 9 => 393873
    | 10 => 393873
    | _ => 0
  | 3 => match j with
    | 4 => 3698031
    | 5 => 2319475
    | 9 => 2319475
    | 10 => 3698031
    | _ => 0
  | 4 => match j with
    | 5 => 3698031
    | 6 => 2319475
    | 10 => 2319475
    | _ => 0
  | 5 => match j with
    | 6 => 3698031
    | 7 => 2319475
    | _ => 0
  | 6 => match j with
    | 7 => 3698031
    | 8 => 2319475
    | _ => 0
  | 7 => match j with
    | 8 => 3698031
    | 9 => 2319475
    | _ => 0
  | 8 => match j with
    | 9 => 3698031
    | 10 => 2319475
    | _ => 0
  | 9 => match j with
    | 10 => 3698031
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 C8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11086 : checkList 11 csP11086 wtP11086 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 P3 P4` of degree 11. -/
def csP11087 : List Comp := [Comp.path 1, Comp.path 3, Comp.path 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11087 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 144928
    | 3 => 144928
    | 4 => 144928
    | 6 => 144928
    | _ => 0
  | 1 => match j with
    | 1 => 144928
    | 2 => 2608696
    | 3 => 2318841
    | _ => 0
  | 2 => match j with
    | 3 => 2608696
    | 5 => 1449275
    | 7 => 434783
    | 8 => 869565
    | 9 => 869565
    | 10 => 434783
    | _ => 0
  | 3 => match j with
    | 3 => 144928
    | _ => 0
  | 4 => match j with
    | 4 => 144928
    | 5 => 2608696
    | 6 => 2318841
    | _ => 0
  | 5 => match j with
    | 6 => 2608696
    | 7 => 434783
    | 8 => 869565
    | 9 => 869565
    | 10 => 434783
    | _ => 0
  | 6 => match j with
    | 6 => 144928
    | _ => 0
  | 7 => match j with
    | 8 => 869565
    | 9 => 289855
    | _ => 0
  | 8 => match j with
    | 9 => 869565
    | 10 => 289855
    | _ => 0
  | 9 => match j with
    | 10 => 869565
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 P3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11087 : checkList 11 csP11087 wtP11087 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
