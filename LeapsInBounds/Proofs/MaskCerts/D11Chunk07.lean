module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P1 P3 P3 P3` of degree 11. -/
def csP11056 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 3, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11056 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 3333333
    | 4 => 4444444
    | _ => 0
  | 3 => match j with
    | 4 => 3333333
    | 6 => 2222222
    | 9 => 2222222
    | _ => 0
  | 5 => match j with
    | 6 => 3333333
    | 7 => 4444444
    | _ => 0
  | 6 => match j with
    | 7 => 3333333
    | 9 => 2222222
    | _ => 0
  | 8 => match j with
    | 9 => 3333333
    | 10 => 4444444
    | _ => 0
  | 9 => match j with
    | 10 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P3 P3 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11056 : checkList 11 csP11056 wtP11056 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P3 P3 C3` of degree 11. -/
def csP11057 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11057 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 2857143
    | 4 => 3809524
    | 6 => 952381
    | 8 => 476190
    | 9 => 476190
    | 10 => 476190
    | _ => 0
  | 3 => match j with
    | 4 => 2857143
    | 5 => 952381
    | 7 => 952381
    | 8 => 1904762
    | 9 => 1904762
    | 10 => 1904762
    | _ => 0
  | 4 => match j with
    | 6 => 952381
    | 8 => 476190
    | 9 => 476190
    | 10 => 476190
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | 7 => 3809524
    | 8 => 476190
    | 9 => 476190
    | 10 => 476190
    | _ => 0
  | 6 => match j with
    | 7 => 2857143
    | 8 => 1904762
    | 9 => 1904762
    | 10 => 1904762
    | _ => 0
  | 7 => match j with
    | 8 => 476190
    | 9 => 476190
    | 10 => 476190
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P3 P3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11057 : checkList 11 csP11057 wtP11057 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P3 C3 C3` of degree 11. -/
def csP11058 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11058 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P3 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11058 : checkList 11 csP11058 wtP11058 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P3 P6` of degree 11. -/
def csP11059 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11059 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 5 => 149254
    | 10 => 149254
    | _ => 0
  | 1 => match j with
    | 5 => 149254
    | 10 => 149254
    | _ => 0
  | 2 => match j with
    | 3 => 995025
    | 4 => 398010
    | 5 => 49751
    | 6 => 398010
    | 9 => 398010
    | 10 => 49751
    | _ => 0
  | 3 => match j with
    | 4 => 995025
    | 5 => 149254
    | 6 => 995025
    | 9 => 995025
    | 10 => 149254
    | _ => 0
  | 4 => match j with
    | 5 => 49751
    | 6 => 398010
    | 9 => 398010
    | 10 => 49751
    | _ => 0
  | 5 => match j with
    | 6 => 1741294
    | 7 => 1442786
    | _ => 0
  | 6 => match j with
    | 7 => 1741294
    | 8 => 447761
    | 9 => 1044776
    | _ => 0
  | 7 => match j with
    | 8 => 447761
    | 9 => 447761
    | _ => 0
  | 8 => match j with
    | 9 => 1741294
    | 10 => 1442786
    | _ => 0
  | 9 => match j with
    | 10 => 1741294
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P3 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11059 : checkList 11 csP11059 wtP11059 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P3 C6` of degree 11. -/
def csP11060 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11060 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 2 => 681818
    | 4 => 681818
    | _ => 0
  | 1 => match j with
    | 2 => 681818
    | 4 => 681818
    | _ => 0
  | 2 => match j with
    | 3 => 227273
    | _ => 0
  | 3 => match j with
    | 4 => 227273
    | _ => 0
  | 5 => match j with
    | 6 => 3636364
    | 7 => 3181818
    | 8 => 2272727
    | 9 => 3181818
    | 10 => 3636364
    | _ => 0
  | 6 => match j with
    | 7 => 3636364
    | 8 => 3181818
    | 9 => 2272727
    | 10 => 3181818
    | _ => 0
  | 7 => match j with
    | 8 => 3636364
    | 9 => 3181818
    | 10 => 2272727
    | _ => 0
  | 8 => match j with
    | 9 => 3636364
    | 10 => 3181818
    | _ => 0
  | 9 => match j with
    | 10 => 3636364
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P3 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11060 : checkList 11 csP11060 wtP11060 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 C3 C3 C3` of degree 11. -/
def csP11061 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11061 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | _ => 0
  | 3 => match j with
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | _ => 0
  | 4 => match j with
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | _ => 0
  | 5 => match j with
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | _ => 0
  | 6 => match j with
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | _ => 0
  | 7 => match j with
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 C3 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11061 : checkList 11 csP11061 wtP11061 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 C3 P6` of degree 11. -/
def csP11062 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11062 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 5 => 1052632
    | 6 => 1052632
    | 7 => 526316
    | 8 => 526316
    | 9 => 1052632
    | 10 => 1052632
    | _ => 0
  | 3 => match j with
    | 5 => 1052632
    | 6 => 1052632
    | 7 => 526316
    | 8 => 526316
    | 9 => 1052632
    | 10 => 1052632
    | _ => 0
  | 4 => match j with
    | 5 => 1052632
    | 6 => 1052632
    | 7 => 526316
    | 8 => 526316
    | 9 => 1052632
    | 10 => 1052632
    | _ => 0
  | 5 => match j with
    | 6 => 2105263
    | _ => 0
  | 7 => match j with
    | 8 => 5263158
    | _ => 0
  | 9 => match j with
    | 10 => 2105263
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 C3 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11062 : checkList 11 csP11062 wtP11062 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 C3 C6` of degree 11. -/
def csP11063 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11063 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 2 => 487805
    | 3 => 487805
    | 4 => 487805
    | _ => 0
  | 1 => match j with
    | 2 => 487805
    | 3 => 487805
    | 4 => 487805
    | _ => 0
  | 2 => match j with
    | 5 => 487805
    | 6 => 487805
    | 7 => 487805
    | 8 => 487805
    | 9 => 487805
    | 10 => 487805
    | _ => 0
  | 3 => match j with
    | 5 => 487805
    | 6 => 487805
    | 7 => 487805
    | 8 => 487805
    | 9 => 487805
    | 10 => 487805
    | _ => 0
  | 4 => match j with
    | 5 => 487805
    | 6 => 487805
    | 7 => 487805
    | 8 => 487805
    | 9 => 487805
    | 10 => 487805
    | _ => 0
  | 5 => match j with
    | 6 => 5609756
    | 7 => 3414634
    | 9 => 3414634
    | 10 => 5609756
    | _ => 0
  | 6 => match j with
    | 7 => 5609756
    | 8 => 3414634
    | 10 => 3414634
    | _ => 0
  | 7 => match j with
    | 8 => 5609756
    | 9 => 3414634
    | _ => 0
  | 8 => match j with
    | 9 => 5609756
    | 10 => 3414634
    | _ => 0
  | 9 => match j with
    | 10 => 5609756
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 C3 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11063 : checkList 11 csP11063 wtP11063 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
