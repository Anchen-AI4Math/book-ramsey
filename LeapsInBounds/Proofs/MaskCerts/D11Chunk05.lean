module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P1 P1 C3 C5` of degree 11. -/
def csP11040 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11040 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 C3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11040 : checkList 11 csP11040 wtP11040 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P4 P4` of degree 11. -/
def csP11041 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 4, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11041 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 625000
    | _ => 0
  | 1 => match j with
    | 1 => 625000
    | _ => 0
  | 2 => match j with
    | 2 => 625000
    | _ => 0
  | 3 => match j with
    | 4 => 1875000
    | 5 => 1875000
    | _ => 0
  | 4 => match j with
    | 5 => 4375000
    | 6 => 1875000
    | 8 => 1250000
    | 9 => 1250000
    | _ => 0
  | 5 => match j with
    | 6 => 1875000
    | 8 => 1250000
    | 9 => 1250000
    | _ => 0
  | 7 => match j with
    | 8 => 1875000
    | 9 => 1875000
    | _ => 0
  | 8 => match j with
    | 9 => 4375000
    | 10 => 1875000
    | _ => 0
  | 9 => match j with
    | 10 => 1875000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P4 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11041 : checkList 11 csP11041 wtP11041 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P4 C4` of degree 11. -/
def csP11042 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11042 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11042 : checkList 11 csP11042 wtP11042 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 C4 C4` of degree 11. -/
def csP11043 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11043 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 3333333
    | 5 => 6666667
    | 6 => 3333333
    | _ => 0
  | 4 => match j with
    | 5 => 3333333
    | 6 => 6666667
    | _ => 0
  | 5 => match j with
    | 6 => 3333333
    | _ => 0
  | 7 => match j with
    | 8 => 3333333
    | 9 => 6666667
    | 10 => 3333333
    | _ => 0
  | 8 => match j with
    | 9 => 3333333
    | 10 => 6666667
    | _ => 0
  | 9 => match j with
    | 10 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 C4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11043 : checkList 11 csP11043 wtP11043 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P8` of degree 11. -/
def csP11044 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11044 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 833333
    | 5 => 666667
    | 10 => 333333
    | _ => 0
  | 4 => match j with
    | 5 => 1333333
    | 6 => 833333
    | 7 => 666667
    | 8 => 166667
    | _ => 0
  | 5 => match j with
    | 6 => 1500000
    | 7 => 1000000
    | 8 => 333333
    | 9 => 166667
    | _ => 0
  | 6 => match j with
    | 7 => 2333333
    | 8 => 1000000
    | 9 => 666667
    | _ => 0
  | 7 => match j with
    | 8 => 1500000
    | 9 => 833333
    | _ => 0
  | 8 => match j with
    | 9 => 1333333
    | 10 => 666667
    | _ => 0
  | 9 => match j with
    | 10 => 833333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11044 : checkList 11 csP11044 wtP11044 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 C8` of degree 11. -/
def csP11045 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11045 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 5714286
    | 5 => 4285714
    | 9 => 4285714
    | 10 => 5714286
    | _ => 0
  | 4 => match j with
    | 5 => 5714286
    | 6 => 4285714
    | 10 => 4285714
    | _ => 0
  | 5 => match j with
    | 6 => 5714286
    | 7 => 4285714
    | _ => 0
  | 6 => match j with
    | 7 => 5714286
    | 8 => 4285714
    | _ => 0
  | 7 => match j with
    | 8 => 5714286
    | 9 => 4285714
    | _ => 0
  | 8 => match j with
    | 9 => 5714286
    | 10 => 4285714
    | _ => 0
  | 9 => match j with
    | 10 => 5714286
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 C8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11045 : checkList 11 csP11045 wtP11045 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 P2 P2 P3` of degree 11. -/
def csP11046 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11046 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 6000000
    | 4 => 4000000
    | 5 => 4000000
    | 6 => 4000000
    | 7 => 4000000
    | _ => 0
  | 3 => match j with
    | 4 => 4000000
    | 5 => 4000000
    | 6 => 4000000
    | 7 => 4000000
    | _ => 0
  | 4 => match j with
    | 5 => 6000000
    | 6 => 4000000
    | 7 => 4000000
    | _ => 0
  | 5 => match j with
    | 6 => 4000000
    | 7 => 4000000
    | _ => 0
  | 6 => match j with
    | 7 => 6000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 P2 P2 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11046 : checkList 11 csP11046 wtP11046 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 P2 P2 C3` of degree 11. -/
def csP11047 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11047 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 8000000
    | 4 => 2000000
    | 5 => 2000000
    | 6 => 2000000
    | 7 => 2000000
    | _ => 0
  | 3 => match j with
    | 4 => 2000000
    | 5 => 2000000
    | 6 => 2000000
    | 7 => 2000000
    | _ => 0
  | 4 => match j with
    | 5 => 8000000
    | 6 => 2000000
    | 7 => 2000000
    | _ => 0
  | 5 => match j with
    | 6 => 2000000
    | 7 => 2000000
    | _ => 0
  | 6 => match j with
    | 7 => 8000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 P2 P2 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11047 : checkList 11 csP11047 wtP11047 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
