module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P1 P1 P1` of degree 10. -/
def csP10000 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10000 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 10000000
    | 2 => 10000000
    | 3 => 10000000
    | 4 => 10000000
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
  | 1 => match j with
    | 2 => 10000000
    | 3 => 10000000
    | 4 => 10000000
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
  | 2 => match j with
    | 3 => 10000000
    | 4 => 10000000
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
  | 3 => match j with
    | 4 => 10000000
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
  | 4 => match j with
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
  | 5 => match j with
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
  | 6 => match j with
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
  | 7 => match j with
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
  | 8 => match j with
    | 9 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P1 P1 P1 P1`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10000 : checkList 10 csP10000 wtP10000 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P1 P2` of degree 10. -/
def csP10001 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10001 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 4444444
    | 2 => 4444444
    | 3 => 4444444
    | 4 => 4444444
    | 5 => 4444444
    | 6 => 4444444
    | 7 => 4444444
    | 8 => 5555556
    | 9 => 5555556
    | _ => 0
  | 1 => match j with
    | 2 => 4444444
    | 3 => 4444444
    | 4 => 4444444
    | 5 => 4444444
    | 6 => 4444444
    | 7 => 4444444
    | 8 => 5555556
    | 9 => 5555556
    | _ => 0
  | 2 => match j with
    | 3 => 4444444
    | 4 => 4444444
    | 5 => 4444444
    | 6 => 4444444
    | 7 => 4444444
    | 8 => 5555556
    | 9 => 5555556
    | _ => 0
  | 3 => match j with
    | 4 => 4444444
    | 5 => 4444444
    | 6 => 4444444
    | 7 => 4444444
    | 8 => 5555556
    | 9 => 5555556
    | _ => 0
  | 4 => match j with
    | 5 => 4444444
    | 6 => 4444444
    | 7 => 4444444
    | 8 => 5555556
    | 9 => 5555556
    | _ => 0
  | 5 => match j with
    | 6 => 4444444
    | 7 => 4444444
    | 8 => 5555556
    | 9 => 5555556
    | _ => 0
  | 6 => match j with
    | 7 => 4444444
    | 8 => 5555556
    | 9 => 5555556
    | _ => 0
  | 7 => match j with
    | 8 => 5555556
    | 9 => 5555556
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P1 P1 P2`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10001 : checkList 10 csP10001 wtP10001 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P3` of degree 10. -/
def csP10002 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10002 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 6000000
    | 1 => 4000000
    | 2 => 4000000
    | 3 => 4000000
    | 4 => 4000000
    | 5 => 4000000
    | 6 => 4000000
    | _ => 0
  | 1 => match j with
    | 1 => 6000000
    | 2 => 4000000
    | 3 => 4000000
    | 4 => 4000000
    | 5 => 4000000
    | 6 => 4000000
    | _ => 0
  | 2 => match j with
    | 2 => 6000000
    | 3 => 4000000
    | 4 => 4000000
    | 5 => 4000000
    | 6 => 4000000
    | _ => 0
  | 3 => match j with
    | 3 => 6000000
    | 4 => 4000000
    | 5 => 4000000
    | 6 => 4000000
    | _ => 0
  | 4 => match j with
    | 4 => 6000000
    | 5 => 4000000
    | 6 => 4000000
    | _ => 0
  | 5 => match j with
    | 5 => 6000000
    | 6 => 4000000
    | _ => 0
  | 6 => match j with
    | 6 => 6000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P1 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10002 : checkList 10 csP10002 wtP10002 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 C3` of degree 10. -/
def csP10003 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10003 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 7192982
    | 1 => 1228070
    | 2 => 1228070
    | 3 => 1228070
    | 4 => 1228070
    | 5 => 1228070
    | 6 => 1228070
    | 7 => 1578947
    | 8 => 1578947
    | 9 => 1578947
    | _ => 0
  | 1 => match j with
    | 1 => 7192982
    | 2 => 1228070
    | 3 => 1228070
    | 4 => 1228070
    | 5 => 1228070
    | 6 => 1228070
    | 7 => 1578947
    | 8 => 1578947
    | 9 => 1578947
    | _ => 0
  | 2 => match j with
    | 2 => 7192982
    | 3 => 1228070
    | 4 => 1228070
    | 5 => 1228070
    | 6 => 1228070
    | 7 => 1578947
    | 8 => 1578947
    | 9 => 1578947
    | _ => 0
  | 3 => match j with
    | 3 => 7192982
    | 4 => 1228070
    | 5 => 1228070
    | 6 => 1228070
    | 7 => 1578947
    | 8 => 1578947
    | 9 => 1578947
    | _ => 0
  | 4 => match j with
    | 4 => 7192982
    | 5 => 1228070
    | 6 => 1228070
    | 7 => 1578947
    | 8 => 1578947
    | 9 => 1578947
    | _ => 0
  | 5 => match j with
    | 5 => 7192982
    | 6 => 1228070
    | 7 => 1578947
    | 8 => 1578947
    | 9 => 1578947
    | _ => 0
  | 6 => match j with
    | 6 => 7192982
    | 7 => 1578947
    | 8 => 1578947
    | 9 => 1578947
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P1 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10003 : checkList 10 csP10003 wtP10003 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P2 P2` of degree 10. -/
def csP10004 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10004 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 5000000
    | 1 => 3333333
    | 2 => 3333333
    | 3 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | 6 => 1666667
    | 7 => 1666667
    | 8 => 1666667
    | 9 => 1666667
    | _ => 0
  | 1 => match j with
    | 1 => 5000000
    | 2 => 3333333
    | 3 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | 6 => 1666667
    | 7 => 1666667
    | 8 => 1666667
    | 9 => 1666667
    | _ => 0
  | 2 => match j with
    | 2 => 5000000
    | 3 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | 6 => 1666667
    | 7 => 1666667
    | 8 => 1666667
    | 9 => 1666667
    | _ => 0
  | 3 => match j with
    | 3 => 5000000
    | 4 => 3333333
    | 5 => 3333333
    | 6 => 1666667
    | 7 => 1666667
    | 8 => 1666667
    | 9 => 1666667
    | _ => 0
  | 4 => match j with
    | 4 => 5000000
    | 5 => 3333333
    | 6 => 1666667
    | 7 => 1666667
    | 8 => 1666667
    | 9 => 1666667
    | _ => 0
  | 5 => match j with
    | 5 => 5000000
    | 6 => 1666667
    | 7 => 1666667
    | 8 => 1666667
    | 9 => 1666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P2 P2`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10004 : checkList 10 csP10004 wtP10004 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P4` of degree 10. -/
def csP10005 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10005 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 6666667
    | 1 => 3333333
    | 2 => 3333333
    | 3 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 1 => match j with
    | 1 => 6666667
    | 2 => 3333333
    | 3 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 2 => match j with
    | 2 => 6666667
    | 3 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 3 => match j with
    | 3 => 6666667
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 4 => match j with
    | 4 => 6666667
    | 5 => 3333333
    | _ => 0
  | 5 => match j with
    | 5 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10005 : checkList 10 csP10005 wtP10005 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P1 C4` of degree 10. -/
def csP10006 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10006 (i j : ℕ) : ℕ :=
  match i with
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

/- The reflected certificate of `P1 P1 P1 P1 P1 P1 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10006 : checkList 10 csP10006 wtP10006 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P2 P3` of degree 10. -/
def csP10007 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10007 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 3333333
    | 1 => 1666667
    | 2 => 1666667
    | 3 => 1666667
    | 4 => 1666667
    | 5 => 1666667
    | 6 => 1666667
    | _ => 0
  | 1 => match j with
    | 1 => 3333333
    | 2 => 1666667
    | 3 => 1666667
    | 4 => 1666667
    | 5 => 1666667
    | 6 => 1666667
    | _ => 0
  | 2 => match j with
    | 2 => 3333333
    | 3 => 1666667
    | 4 => 1666667
    | 5 => 1666667
    | 6 => 1666667
    | _ => 0
  | 3 => match j with
    | 3 => 3333333
    | 4 => 1666667
    | 5 => 1666667
    | 6 => 1666667
    | _ => 0
  | 4 => match j with
    | 4 => 3333333
    | 5 => 1666667
    | 6 => 1666667
    | _ => 0
  | 5 => match j with
    | 6 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P2 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10007 : checkList 10 csP10007 wtP10007 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P2 C3` of degree 10. -/
def csP10008 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10008 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 6666667
    | 1 => 1333333
    | 2 => 1333333
    | 3 => 1333333
    | 4 => 1333333
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | _ => 0
  | 1 => match j with
    | 1 => 6666667
    | 2 => 1333333
    | 3 => 1333333
    | 4 => 1333333
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | _ => 0
  | 2 => match j with
    | 2 => 6666667
    | 3 => 1333333
    | 4 => 1333333
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | _ => 0
  | 3 => match j with
    | 3 => 6666667
    | 4 => 1333333
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | _ => 0
  | 4 => match j with
    | 4 => 6666667
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P2 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10008 : checkList 10 csP10008 wtP10008 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 P5` of degree 10. -/
def csP10009 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10009 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 5000000
    | 1 => 5000000
    | 2 => 5000000
    | 3 => 5000000
    | 4 => 5000000
    | _ => 0
  | 1 => match j with
    | 1 => 5000000
    | 2 => 5000000
    | 3 => 5000000
    | 4 => 5000000
    | _ => 0
  | 2 => match j with
    | 2 => 5000000
    | 3 => 5000000
    | 4 => 5000000
    | _ => 0
  | 3 => match j with
    | 3 => 5000000
    | 4 => 5000000
    | _ => 0
  | 4 => match j with
    | 4 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P1 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10009 : checkList 10 csP10009 wtP10009 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P1 C5` of degree 10. -/
def csP10010 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10010 (i j : ℕ) : ℕ :=
  match i with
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

/- The reflected certificate of `P1 P1 P1 P1 P1 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10010 : checkList 10 csP10010 wtP10010 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P2 P2 P2` of degree 10. -/
def csP10011 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10011 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 5000000
    | 1 => 2000000
    | 2 => 2000000
    | 3 => 2000000
    | 4 => 1000000
    | 5 => 1000000
    | 6 => 1000000
    | 7 => 1000000
    | 8 => 1000000
    | 9 => 1000000
    | _ => 0
  | 1 => match j with
    | 1 => 5000000
    | 2 => 2000000
    | 3 => 2000000
    | 4 => 1000000
    | 5 => 1000000
    | 6 => 1000000
    | 7 => 1000000
    | 8 => 1000000
    | 9 => 1000000
    | _ => 0
  | 2 => match j with
    | 2 => 5000000
    | 3 => 2000000
    | 4 => 1000000
    | 5 => 1000000
    | 6 => 1000000
    | 7 => 1000000
    | 8 => 1000000
    | 9 => 1000000
    | _ => 0
  | 3 => match j with
    | 3 => 5000000
    | 4 => 1000000
    | 5 => 1000000
    | 6 => 1000000
    | 7 => 1000000
    | 8 => 1000000
    | 9 => 1000000
    | _ => 0
  | 4 => match j with
    | 5 => 2000000
    | _ => 0
  | 6 => match j with
    | 7 => 2000000
    | _ => 0
  | 8 => match j with
    | 9 => 2000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P2 P2 P2`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10011 : checkList 10 csP10011 wtP10011 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P2 P4` of degree 10. -/
def csP10012 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10012 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 3333333
    | 1 => 1666667
    | 2 => 1666667
    | 3 => 1666667
    | 4 => 1666667
    | 5 => 1666667
    | _ => 0
  | 1 => match j with
    | 1 => 3333333
    | 2 => 1666667
    | 3 => 1666667
    | 4 => 1666667
    | 5 => 1666667
    | _ => 0
  | 2 => match j with
    | 2 => 3333333
    | 3 => 1666667
    | 4 => 1666667
    | 5 => 1666667
    | _ => 0
  | 3 => match j with
    | 3 => 3333333
    | 4 => 1666667
    | 5 => 1666667
    | _ => 0
  | 4 => match j with
    | 5 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P2 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10012 : checkList 10 csP10012 wtP10012 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P2 C4` of degree 10. -/
def csP10013 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10013 (i j : ℕ) : ℕ :=
  match i with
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

/- The reflected certificate of `P1 P1 P1 P1 P2 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10013 : checkList 10 csP10013 wtP10013 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P3 P3` of degree 10. -/
def csP10014 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10014 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 1724138
    | 1 => 689655
    | 2 => 689655
    | 3 => 689655
    | 5 => 862069
    | 8 => 862069
    | _ => 0
  | 1 => match j with
    | 1 => 1724138
    | 2 => 689655
    | 3 => 689655
    | 5 => 862069
    | 8 => 862069
    | _ => 0
  | 2 => match j with
    | 2 => 1724138
    | 3 => 689655
    | 5 => 862069
    | 8 => 862069
    | _ => 0
  | 3 => match j with
    | 3 => 1724138
    | 5 => 862069
    | 8 => 862069
    | _ => 0
  | 4 => match j with
    | 5 => 2586207
    | 6 => 2413793
    | 8 => 344828
    | _ => 0
  | 5 => match j with
    | 6 => 2586207
    | 7 => 344828
    | 8 => 1379310
    | 9 => 344828
    | _ => 0
  | 6 => match j with
    | 8 => 344828
    | _ => 0
  | 7 => match j with
    | 8 => 2586207
    | 9 => 2413793
    | _ => 0
  | 8 => match j with
    | 9 => 2586207
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P3 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10014 : checkList 10 csP10014 wtP10014 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P3 C3` of degree 10. -/
def csP10015 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10015 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 6666667
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | 1 => match j with
    | 1 => 6666667
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | 2 => match j with
    | 2 => 6666667
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | 3 => match j with
    | 3 => 6666667
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10015 : checkList 10 csP10015 wtP10015 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
