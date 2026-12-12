module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P2 P2 C3 P4` of degree 11. -/
def csP11112 : List Comp := [Comp.path 2, Comp.path 2, Comp.cycle 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11112 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P2 P2 C3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11112 : checkList 11 csP11112 wtP11112 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 C3 C4` of degree 11. -/
def csP11113 : List Comp := [Comp.path 2, Comp.path 2, Comp.cycle 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11113 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P2 P2 C3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11113 : checkList 11 csP11113 wtP11113 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P7` of degree 11. -/
def csP11114 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11114 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P2 P2 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11114 : checkList 11 csP11114 wtP11114 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 C7` of degree 11. -/
def csP11115 : List Comp := [Comp.path 2, Comp.path 2, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11115 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P2 P2 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11115 : checkList 11 csP11115 wtP11115 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P3 P3 P3` of degree 11. -/
def csP11116 : List Comp := [Comp.path 2, Comp.path 3, Comp.path 3, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11116 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 2571429
    | 2 => 285714
    | 3 => 428571
    | 4 => 285714
    | 5 => 285714
    | 6 => 428571
    | 7 => 285714
    | 8 => 285714
    | 9 => 428571
    | 10 => 285714
    | _ => 0
  | 1 => match j with
    | 2 => 285714
    | 3 => 428571
    | 4 => 285714
    | 5 => 285714
    | 6 => 428571
    | 7 => 285714
    | 8 => 285714
    | 9 => 428571
    | 10 => 285714
    | _ => 0
  | 2 => match j with
    | 3 => 1857143
    | 4 => 3619048
    | _ => 0
  | 3 => match j with
    | 4 => 1857143
    | 6 => 1238095
    | 9 => 1238095
    | _ => 0
  | 5 => match j with
    | 6 => 1857143
    | 7 => 3619048
    | _ => 0
  | 6 => match j with
    | 7 => 1857143
    | 9 => 1238095
    | _ => 0
  | 8 => match j with
    | 9 => 1857143
    | 10 => 3619048
    | _ => 0
  | 9 => match j with
    | 10 => 1857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P3 P3 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11116 : checkList 11 csP11116 wtP11116 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P3 P3 C3` of degree 11. -/
def csP11117 : List Comp := [Comp.path 2, Comp.path 3, Comp.path 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11117 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 3333333
    | 4 => 2222222
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 1111111
    | _ => 0
  | 3 => match j with
    | 4 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | 10 => 3333333
    | _ => 0
  | 4 => match j with
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 1111111
    | _ => 0
  | 5 => match j with
    | 6 => 3333333
    | 7 => 2222222
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 1111111
    | _ => 0
  | 6 => match j with
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | 10 => 3333333
    | _ => 0
  | 7 => match j with
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 1111111
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P3 P3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11117 : checkList 11 csP11117 wtP11117 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P3 C3 C3` of degree 11. -/
def csP11118 : List Comp := [Comp.path 2, Comp.path 3, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11118 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 7142857
    | _ => 0
  | 3 => match j with
    | 4 => 7142857
    | _ => 0
  | 5 => match j with
    | 8 => 2857143
    | 9 => 2857143
    | 10 => 2857143
    | _ => 0
  | 6 => match j with
    | 8 => 2857143
    | 9 => 2857143
    | 10 => 2857143
    | _ => 0
  | 7 => match j with
    | 8 => 2857143
    | 9 => 2857143
    | 10 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P3 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11118 : checkList 11 csP11118 wtP11118 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P3 P6` of degree 11. -/
def csP11119 : List Comp := [Comp.path 2, Comp.path 3, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11119 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 2200000
    | 3 => 600000
    | 5 => 200000
    | 6 => 800000
    | 7 => 600000
    | 8 => 600000
    | 9 => 800000
    | 10 => 200000
    | _ => 0
  | 1 => match j with
    | 3 => 600000
    | 5 => 200000
    | 6 => 800000
    | 7 => 600000
    | 8 => 600000
    | 9 => 800000
    | 10 => 200000
    | _ => 0
  | 2 => match j with
    | 3 => 400000
    | 4 => 800000
    | _ => 0
  | 3 => match j with
    | 4 => 400000
    | 6 => 100000
    | 7 => 100000
    | 8 => 100000
    | 9 => 100000
    | _ => 0
  | 5 => match j with
    | 6 => 800000
    | 7 => 600000
    | 9 => 200000
    | _ => 0
  | 6 => match j with
    | 7 => 1000000
    | 8 => 400000
    | 9 => 200000
    | 10 => 200000
    | _ => 0
  | 7 => match j with
    | 8 => 1000000
    | 9 => 400000
    | _ => 0
  | 8 => match j with
    | 9 => 1000000
    | 10 => 600000
    | _ => 0
  | 9 => match j with
    | 10 => 800000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P3 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11119 : checkList 11 csP11119 wtP11119 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
