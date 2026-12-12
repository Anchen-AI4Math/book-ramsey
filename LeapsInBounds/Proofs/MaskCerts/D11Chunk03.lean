module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P1 P1 P1 P3 C4` of degree 11. -/
def csP11024 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11024 (i j : ℕ) : ℕ :=
  match i with
  | 7 => match j with
    | 8 => 6666667
    | 9 => 3333333
    | 10 => 6666667
    | _ => 0
  | 8 => match j with
    | 9 => 6666667
    | 10 => 3333333
    | _ => 0
  | 9 => match j with
    | 10 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11024 : checkList 11 csP11024 wtP11024 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 C3 P4` of degree 11. -/
def csP11025 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11025 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 2857143
    | _ => 0
  | 1 => match j with
    | 1 => 2857143
    | _ => 0
  | 2 => match j with
    | 2 => 2857143
    | _ => 0
  | 3 => match j with
    | 3 => 2857143
    | _ => 0
  | 4 => match j with
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 5 => match j with
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 6 => match j with
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 7 => match j with
    | 8 => 4285714
    | _ => 0
  | 9 => match j with
    | 10 => 4285714
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 C3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11025 : checkList 11 csP11025 wtP11025 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 C3 C4` of degree 11. -/
def csP11026 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11026 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 5 => match j with
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 6 => match j with
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 7 => match j with
    | 8 => 2857143
    | 9 => 5714286
    | 10 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | 10 => 5714286
    | _ => 0
  | 9 => match j with
    | 10 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 C3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11026 : checkList 11 csP11026 wtP11026 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P7` of degree 11. -/
def csP11027 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11027 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 1600000
    | 6 => 1200000
    | _ => 0
  | 5 => match j with
    | 6 => 2000000
    | 7 => 1200000
    | 8 => 800000
    | 9 => 800000
    | _ => 0
  | 6 => match j with
    | 7 => 1600000
    | 8 => 800000
    | 9 => 800000
    | _ => 0
  | 7 => match j with
    | 8 => 1600000
    | 9 => 1200000
    | _ => 0
  | 8 => match j with
    | 9 => 2000000
    | 10 => 1200000
    | _ => 0
  | 9 => match j with
    | 10 => 1600000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11027 : checkList 11 csP11027 wtP11027 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 C7` of degree 11. -/
def csP11028 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11028 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P1 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11028 : checkList 11 csP11028 wtP11028 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P2 P2 P2 P2` of degree 11. -/
def csP11029 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11029 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 6666667
    | 5 => 3333333
    | 6 => 3333333
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | 10 => 3333333
    | _ => 0
  | 4 => match j with
    | 5 => 3333333
    | 6 => 3333333
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | 10 => 3333333
    | _ => 0
  | 5 => match j with
    | 6 => 6666667
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | 10 => 3333333
    | _ => 0
  | 6 => match j with
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | 10 => 3333333
    | _ => 0
  | 7 => match j with
    | 8 => 6666667
    | 9 => 3333333
    | 10 => 3333333
    | _ => 0
  | 8 => match j with
    | 9 => 3333333
    | 10 => 3333333
    | _ => 0
  | 9 => match j with
    | 10 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P2 P2 P2 P2`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11029 : checkList 11 csP11029 wtP11029 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P2 P2 P4` of degree 11. -/
def csP11030 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11030 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 5000000
    | 5 => 5000000
    | 6 => 5000000
    | _ => 0
  | 4 => match j with
    | 5 => 5000000
    | 6 => 5000000
    | _ => 0
  | 5 => match j with
    | 6 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P2 P2 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11030 : checkList 11 csP11030 wtP11030 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P2 P2 C4` of degree 11. -/
def csP11031 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11031 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P2 P2 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11031 : checkList 11 csP11031 wtP11031 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
