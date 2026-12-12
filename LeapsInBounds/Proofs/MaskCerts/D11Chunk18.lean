module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `C3 P8` of degree 11. -/
def csP11144 : List Comp := [Comp.cycle 3, Comp.path 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11144 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 4 => 1428571
    | 9 => 1428571
    | _ => 0
  | 1 => match j with
    | 4 => 1428571
    | 9 => 1428571
    | _ => 0
  | 2 => match j with
    | 4 => 1428571
    | 9 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 2857143
    | 5 => 2857143
    | _ => 0
  | 4 => match j with
    | 5 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | 10 => 2857143
    | _ => 0
  | 9 => match j with
    | 10 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `C3 P8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11144 : checkList 11 csP11144 wtP11144 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 C8` of degree 11. -/
def csP11145 : List Comp := [Comp.cycle 3, Comp.cycle 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11145 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 1 => match j with
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 2 => match j with
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | 10 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 5714286
    | 5 => 2857143
    | 9 => 2857143
    | 10 => 5714286
    | _ => 0
  | 4 => match j with
    | 5 => 5714286
    | 6 => 2857143
    | 10 => 2857143
    | _ => 0
  | 5 => match j with
    | 6 => 5714286
    | 7 => 2857143
    | _ => 0
  | 6 => match j with
    | 7 => 5714286
    | 8 => 2857143
    | _ => 0
  | 7 => match j with
    | 8 => 5714286
    | 9 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 5714286
    | 10 => 2857143
    | _ => 0
  | 9 => match j with
    | 10 => 5714286
    | _ => 0
  | _ => 0

/- The reflected certificate of `C3 C8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11145 : checkList 11 csP11145 wtP11145 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P4 P7` of degree 11. -/
def csP11146 : List Comp := [Comp.path 4, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11146 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 232558
    | 3 => 93023
    | _ => 0
  | 1 => match j with
    | 2 => 465116
    | 5 => 139535
    | 9 => 139535
    | _ => 0
  | 2 => match j with
    | 3 => 232558
    | 5 => 139535
    | 9 => 139535
    | _ => 0
  | 4 => match j with
    | 5 => 1023256
    | 6 => 1069767
    | _ => 0
  | 5 => match j with
    | 6 => 1627907
    | 7 => 1255814
    | 8 => 697674
    | 9 => 186047
    | _ => 0
  | 6 => match j with
    | 7 => 2093023
    | 8 => 1116279
    | 9 => 697674
    | _ => 0
  | 7 => match j with
    | 8 => 2093023
    | 9 => 1255814
    | _ => 0
  | 8 => match j with
    | 9 => 1627907
    | 10 => 1069767
    | _ => 0
  | 9 => match j with
    | 10 => 1023256
    | _ => 0
  | _ => 0

/- The reflected certificate of `P4 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11146 : checkList 11 csP11146 wtP11146 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P4 C7` of degree 11. -/
def csP11147 : List Comp := [Comp.path 4, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11147 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 5000000
    | 6 => 3333333
    | 7 => 1666667
    | 8 => 1666667
    | 9 => 3333333
    | 10 => 5000000
    | _ => 0
  | 5 => match j with
    | 6 => 5000000
    | 7 => 3333333
    | 8 => 1666667
    | 9 => 1666667
    | 10 => 3333333
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 3333333
    | 9 => 1666667
    | 10 => 1666667
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 3333333
    | 10 => 1666667
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | 10 => 3333333
    | _ => 0
  | 9 => match j with
    | 10 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P4 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11147 : checkList 11 csP11147 wtP11147 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C4 P7` of degree 11. -/
def csP11148 : List Comp := [Comp.cycle 4, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11148 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 5000000
    | 2 => 5000000
    | 3 => 5000000
    | _ => 0
  | 1 => match j with
    | 2 => 5000000
    | 3 => 5000000
    | _ => 0
  | 2 => match j with
    | 3 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `C4 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11148 : checkList 11 csP11148 wtP11148 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C4 C7` of degree 11. -/
def csP11149 : List Comp := [Comp.cycle 4, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11149 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 1428571
    | 2 => 1428571
    | 3 => 1428571
    | _ => 0
  | 1 => match j with
    | 2 => 1428571
    | 3 => 1428571
    | _ => 0
  | 2 => match j with
    | 3 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 4285714
    | 6 => 2857143
    | 9 => 2857143
    | 10 => 4285714
    | _ => 0
  | 5 => match j with
    | 6 => 4285714
    | 7 => 2857143
    | 10 => 2857143
    | _ => 0
  | 6 => match j with
    | 7 => 4285714
    | 8 => 2857143
    | _ => 0
  | 7 => match j with
    | 8 => 4285714
    | 9 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 4285714
    | 10 => 2857143
    | _ => 0
  | 9 => match j with
    | 10 => 4285714
    | _ => 0
  | _ => 0

/- The reflected certificate of `C4 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11149 : checkList 11 csP11149 wtP11149 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P5 P6` of degree 11. -/
def csP11150 : List Comp := [Comp.path 5, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11150 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 1666667
    | 2 => 922131
    | 3 => 198087
    | 6 => 177596
    | 9 => 177596
    | _ => 0
  | 1 => match j with
    | 2 => 1427596
    | 3 => 1270492
    | 4 => 198087
    | 6 => 573770
    | 9 => 573770
    | _ => 0
  | 2 => match j with
    | 3 => 1427596
    | 4 => 922131
    | 6 => 375683
    | 9 => 375683
    | _ => 0
  | 3 => match j with
    | 4 => 1666667
    | 6 => 573770
    | 9 => 573770
    | _ => 0
  | 4 => match j with
    | 6 => 177596
    | 9 => 177596
    | _ => 0
  | 5 => match j with
    | 6 => 1188525
    | 7 => 990437
    | _ => 0
  | 6 => match j with
    | 7 => 853825
    | 8 => 81967
    | _ => 0
  | 7 => match j with
    | 8 => 273224
    | 9 => 81967
    | _ => 0
  | 8 => match j with
    | 9 => 853825
    | 10 => 990437
    | _ => 0
  | 9 => match j with
    | 10 => 1188525
    | _ => 0
  | _ => 0

/- The reflected certificate of `P5 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11150 : checkList 11 csP11150 wtP11150 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P5 C6` of degree 11. -/
def csP11151 : List Comp := [Comp.path 5, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11151 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 4 => 1052632
    | _ => 0
  | 1 => match j with
    | 2 => 175439
    | _ => 0
  | 2 => match j with
    | 3 => 175439
    | _ => 0
  | 5 => match j with
    | 6 => 3508772
    | 7 => 3157895
    | 8 => 2105263
    | 9 => 3157895
    | 10 => 3508772
    | _ => 0
  | 6 => match j with
    | 7 => 3508772
    | 8 => 3157895
    | 9 => 2105263
    | 10 => 3157895
    | _ => 0
  | 7 => match j with
    | 8 => 3508772
    | 9 => 3157895
    | 10 => 2105263
    | _ => 0
  | 8 => match j with
    | 9 => 3508772
    | 10 => 3157895
    | _ => 0
  | 9 => match j with
    | 10 => 3508772
    | _ => 0
  | _ => 0

/- The reflected certificate of `P5 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11151 : checkList 11 csP11151 wtP11151 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
