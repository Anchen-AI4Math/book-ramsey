module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P3 P3 C4` of degree 11. -/
def csP11088 : List Comp := [Comp.path 1, Comp.path 3, Comp.path 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11088 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 2363636
    | 3 => 4363636
    | _ => 0
  | 2 => match j with
    | 3 => 2363636
    | 7 => 1090909
    | 8 => 1090909
    | 9 => 1090909
    | 10 => 1090909
    | _ => 0
  | 4 => match j with
    | 5 => 2363636
    | 6 => 4363636
    | _ => 0
  | 5 => match j with
    | 6 => 2363636
    | 7 => 1090909
    | 8 => 1090909
    | 9 => 1090909
    | 10 => 1090909
    | _ => 0
  | 7 => match j with
    | 8 => 1454545
    | 9 => 727273
    | 10 => 1454545
    | _ => 0
  | 8 => match j with
    | 9 => 1454545
    | 10 => 727273
    | _ => 0
  | 9 => match j with
    | 10 => 1454545
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 P3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11088 : checkList 11 csP11088 wtP11088 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 C3 P4` of degree 11. -/
def csP11089 : List Comp := [Comp.path 1, Comp.path 3, Comp.cycle 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11089 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 7 => 1250000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 1250000
    | _ => 0
  | 5 => match j with
    | 7 => 1250000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 1250000
    | _ => 0
  | 6 => match j with
    | 7 => 1250000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 1250000
    | _ => 0
  | 7 => match j with
    | 8 => 3750000
    | _ => 0
  | 8 => match j with
    | 9 => 2500000
    | _ => 0
  | 9 => match j with
    | 10 => 3750000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 C3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11089 : checkList 11 csP11089 wtP11089 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 C3 C4` of degree 11. -/
def csP11090 : List Comp := [Comp.path 1, Comp.path 3, Comp.cycle 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11090 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 3 => 2222222
    | _ => 0
  | 4 => match j with
    | 7 => 1111111
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 1111111
    | _ => 0
  | 5 => match j with
    | 7 => 1111111
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 1111111
    | _ => 0
  | 6 => match j with
    | 7 => 1111111
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 1111111
    | _ => 0
  | 7 => match j with
    | 8 => 2222222
    | 9 => 4444444
    | 10 => 2222222
    | _ => 0
  | 8 => match j with
    | 9 => 2222222
    | 10 => 4444444
    | _ => 0
  | 9 => match j with
    | 10 => 2222222
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 C3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11090 : checkList 11 csP11090 wtP11090 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 P7` of degree 11. -/
def csP11091 : List Comp := [Comp.path 1, Comp.path 3, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11091 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 84746
    | 3 => 84746
    | _ => 0
  | 1 => match j with
    | 2 => 1016949
    | 3 => 677966
    | 5 => 296610
    | 9 => 296610
    | _ => 0
  | 2 => match j with
    | 3 => 1016949
    | 5 => 593220
    | 6 => 423729
    | 7 => 254237
    | 8 => 423729
    | 9 => 593220
    | _ => 0
  | 3 => match j with
    | 5 => 296610
    | 9 => 296610
    | _ => 0
  | 4 => match j with
    | 5 => 1228814
    | 6 => 1355932
    | _ => 0
  | 5 => match j with
    | 6 => 1652542
    | 7 => 466102
    | 8 => 466102
    | 9 => 593220
    | _ => 0
  | 6 => match j with
    | 7 => 889831
    | 9 => 466102
    | _ => 0
  | 7 => match j with
    | 8 => 889831
    | 9 => 466102
    | _ => 0
  | 8 => match j with
    | 9 => 1652542
    | 10 => 1355932
    | _ => 0
  | 9 => match j with
    | 10 => 1228814
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11091 : checkList 11 csP11091 wtP11091 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 C7` of degree 11. -/
def csP11092 : List Comp := [Comp.path 1, Comp.path 3, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11092 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 909091
    | 3 => 909091
    | _ => 0
  | 4 => match j with
    | 5 => 5454545
    | 6 => 3636364
    | 9 => 3636364
    | 10 => 5454545
    | _ => 0
  | 5 => match j with
    | 6 => 5454545
    | 7 => 3636364
    | 10 => 3636364
    | _ => 0
  | 6 => match j with
    | 7 => 5454545
    | 8 => 3636364
    | _ => 0
  | 7 => match j with
    | 8 => 5454545
    | 9 => 3636364
    | _ => 0
  | 8 => match j with
    | 9 => 5454545
    | 10 => 3636364
    | _ => 0
  | 9 => match j with
    | 10 => 5454545
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11092 : checkList 11 csP11092 wtP11092 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C3 C3 P4` of degree 11. -/
def csP11093 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.cycle 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11093 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 4 => 2857143
    | 5 => 2857143
    | 6 => 2857143
    | _ => 0
  | 2 => match j with
    | 4 => 2857143
    | 5 => 2857143
    | 6 => 2857143
    | _ => 0
  | 3 => match j with
    | 4 => 2857143
    | 5 => 2857143
    | 6 => 2857143
    | _ => 0
  | 7 => match j with
    | 8 => 7142857
    | _ => 0
  | 9 => match j with
    | 10 => 7142857
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C3 C3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11093 : checkList 11 csP11093 wtP11093 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C3 C3 C4` of degree 11. -/
def csP11094 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.cycle 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11094 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 4 => 4444444
    | 5 => 4444444
    | 6 => 4444444
    | _ => 0
  | 2 => match j with
    | 4 => 4444444
    | 5 => 4444444
    | 6 => 4444444
    | _ => 0
  | 3 => match j with
    | 4 => 4444444
    | 5 => 4444444
    | 6 => 4444444
    | _ => 0
  | 7 => match j with
    | 8 => 5555556
    | 10 => 5555556
    | _ => 0
  | 8 => match j with
    | 9 => 5555556
    | _ => 0
  | 9 => match j with
    | 10 => 5555556
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C3 C3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11094 : checkList 11 csP11094 wtP11094 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C3 P7` of degree 11. -/
def csP11095 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11095 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 5 => 1428571
    | 9 => 1428571
    | _ => 0
  | 2 => match j with
    | 5 => 1428571
    | 9 => 1428571
    | _ => 0
  | 3 => match j with
    | 5 => 1428571
    | 9 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 2857143
    | 6 => 2857143
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | 10 => 2857143
    | _ => 0
  | 9 => match j with
    | 10 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C3 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11095 : checkList 11 csP11095 wtP11095 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
