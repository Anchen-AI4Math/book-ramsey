module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P2 P3 C7` of degree 12. -/
def csP12178 : List Comp := [Comp.path 2, Comp.path 3, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12178 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 5000000
    | 7 => 3333333
    | 8 => 1666667
    | 9 => 1666667
    | 10 => 3333333
    | 11 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 3333333
    | 9 => 1666667
    | 10 => 1666667
    | 11 => 3333333
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 3333333
    | 10 => 1666667
    | 11 => 1666667
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | 10 => 3333333
    | 11 => 1666667
    | _ => 0
  | 9 => match j with
    | 10 => 5000000
    | 11 => 3333333
    | _ => 0
  | 10 => match j with
    | 11 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P3 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12178 : checkList 12 csP12178 wtP12178 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C3 C3 P4` of degree 12. -/
def csP12179 : List Comp := [Comp.path 2, Comp.cycle 3, Comp.cycle 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12179 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | _ => 0
  | 3 => match j with
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | _ => 0
  | 4 => match j with
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 C3 C3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12179 : checkList 12 csP12179 wtP12179 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C3 C3 C4` of degree 12. -/
def csP12180 : List Comp := [Comp.path 2, Comp.cycle 3, Comp.cycle 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12180 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | _ => 0
  | 3 => match j with
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | _ => 0
  | 4 => match j with
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 C3 C3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12180 : checkList 12 csP12180 wtP12180 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C3 P7` of degree 12. -/
def csP12181 : List Comp := [Comp.path 2, Comp.cycle 3, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12181 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P2 C3 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12181 : checkList 12 csP12181 wtP12181 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C3 C7` of degree 12. -/
def csP12182 : List Comp := [Comp.path 2, Comp.cycle 3, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12182 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 5 => 2500000
    | 6 => 2500000
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 3 => match j with
    | 5 => 2500000
    | 6 => 2500000
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 4 => match j with
    | 5 => 2500000
    | 6 => 2500000
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 5 => match j with
    | 6 => 7500000
    | 11 => 7500000
    | _ => 0
  | 6 => match j with
    | 7 => 7500000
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
  | 10 => match j with
    | 11 => 7500000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 C3 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12182 : checkList 12 csP12182 wtP12182 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P4 P6` of degree 12. -/
def csP12183 : List Comp := [Comp.path 2, Comp.path 4, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12183 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 1802935
    | 2 => 471698
    | 3 => 534591
    | 4 => 534591
    | 5 => 471698
    | 7 => 859539
    | 10 => 859539
    | _ => 0
  | 1 => match j with
    | 2 => 471698
    | 3 => 534591
    | 4 => 534591
    | 5 => 471698
    | 7 => 859539
    | 10 => 859539
    | _ => 0
  | 2 => match j with
    | 3 => 702306
    | _ => 0
  | 3 => match j with
    | 4 => 1236897
    | 7 => 576520
    | 8 => 125786
    | 9 => 125786
    | 10 => 576520
    | _ => 0
  | 4 => match j with
    | 5 => 702306
    | 7 => 576520
    | 8 => 125786
    | 9 => 125786
    | 10 => 576520
    | _ => 0
  | 6 => match j with
    | 7 => 859539
    | 8 => 1027254
    | _ => 0
  | 7 => match j with
    | 8 => 1320755
    | _ => 0
  | 8 => match j with
    | 9 => 482180
    | _ => 0
  | 9 => match j with
    | 10 => 1320755
    | 11 => 1027254
    | _ => 0
  | 10 => match j with
    | 11 => 859539
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P4 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12183 : checkList 12 csP12183 wtP12183 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P4 C6` of degree 12. -/
def csP12184 : List Comp := [Comp.path 2, Comp.path 4, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12184 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 2608696
    | 6 => 326087
    | 7 => 326087
    | 8 => 326087
    | 9 => 326087
    | 10 => 326087
    | 11 => 326087
    | _ => 0
  | 3 => match j with
    | 6 => 326087
    | 7 => 326087
    | 8 => 326087
    | 9 => 326087
    | 10 => 326087
    | 11 => 326087
    | _ => 0
  | 4 => match j with
    | 5 => 2608696
    | 6 => 326087
    | 7 => 326087
    | 8 => 326087
    | 9 => 326087
    | 10 => 326087
    | 11 => 326087
    | _ => 0
  | 5 => match j with
    | 6 => 326087
    | 7 => 326087
    | 8 => 326087
    | 9 => 326087
    | 10 => 326087
    | 11 => 326087
    | _ => 0
  | 6 => match j with
    | 7 => 3478261
    | 8 => 3260870
    | 10 => 3260870
    | 11 => 3478261
    | _ => 0
  | 7 => match j with
    | 8 => 3478261
    | 9 => 3260870
    | 11 => 3260870
    | _ => 0
  | 8 => match j with
    | 9 => 3478261
    | 10 => 3260870
    | _ => 0
  | 9 => match j with
    | 10 => 3478261
    | 11 => 3260870
    | _ => 0
  | 10 => match j with
    | 11 => 3478261
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P4 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12184 : checkList 12 csP12184 wtP12184 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C4 P6` of degree 12. -/
def csP12185 : List Comp := [Comp.path 2, Comp.cycle 4, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12185 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P2 C4 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12185 : checkList 12 csP12185 wtP12185 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
