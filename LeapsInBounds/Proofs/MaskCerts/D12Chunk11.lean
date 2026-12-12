module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P3 P3 C3 C3` of degree 12. -/
def csP12194 : List Comp := [Comp.path 3, Comp.path 3, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12194 (i j : ℕ) : ℕ :=
  match i with
  | 6 => match j with
    | 9 => 10000000
    | 10 => 10000000
    | 11 => 10000000
    | _ => 0
  | 7 => match j with
    | 9 => 10000000
    | 10 => 10000000
    | 11 => 10000000
    | _ => 0
  | 8 => match j with
    | 9 => 10000000
    | 10 => 10000000
    | 11 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P3 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12194 : checkList 12 csP12194 wtP12194 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P3 P6` of degree 12. -/
def csP12195 : List Comp := [Comp.path 3, Comp.path 3, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12195 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 3333333
    | _ => 0
  | 1 => match j with
    | 2 => 3333333
    | 4 => 2222222
    | 6 => 1111111
    | 7 => 1111111
    | 10 => 1111111
    | 11 => 1111111
    | _ => 0
  | 3 => match j with
    | 4 => 3333333
    | _ => 0
  | 4 => match j with
    | 5 => 3333333
    | 6 => 1111111
    | 7 => 1111111
    | 10 => 1111111
    | 11 => 1111111
    | _ => 0
  | 6 => match j with
    | 7 => 2222222
    | _ => 0
  | 10 => match j with
    | 11 => 2222222
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P3 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12195 : checkList 12 csP12195 wtP12195 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P3 C6` of degree 12. -/
def csP12196 : List Comp := [Comp.path 3, Comp.path 3, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12196 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 3333333
    | _ => 0
  | 1 => match j with
    | 2 => 3333333
    | 4 => 6666667
    | _ => 0
  | 3 => match j with
    | 4 => 3333333
    | _ => 0
  | 4 => match j with
    | 5 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P3 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12196 : checkList 12 csP12196 wtP12196 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 C3 C3 C3` of degree 12. -/
def csP12197 : List Comp := [Comp.path 3, Comp.cycle 3, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12197 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | 11 => 10000000
    | _ => 0
  | 4 => match j with
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | 11 => 10000000
    | _ => 0
  | 5 => match j with
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | 10 => 10000000
    | 11 => 10000000
    | _ => 0
  | 6 => match j with
    | 9 => 10000000
    | 10 => 10000000
    | 11 => 10000000
    | _ => 0
  | 7 => match j with
    | 9 => 10000000
    | 10 => 10000000
    | 11 => 10000000
    | _ => 0
  | 8 => match j with
    | 9 => 10000000
    | 10 => 10000000
    | 11 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 C3 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12197 : checkList 12 csP12197 wtP12197 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 C3 P6` of degree 12. -/
def csP12198 : List Comp := [Comp.path 3, Comp.cycle 3, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12198 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 2181818
    | 3 => 363636
    | 4 => 363636
    | 5 => 363636
    | _ => 0
  | 1 => match j with
    | 2 => 2181818
    | 3 => 1090909
    | 4 => 1090909
    | 5 => 1090909
    | _ => 0
  | 2 => match j with
    | 3 => 363636
    | 4 => 363636
    | 5 => 363636
    | _ => 0
  | 3 => match j with
    | 6 => 181818
    | 7 => 363636
    | 8 => 1454545
    | 9 => 1454545
    | 10 => 363636
    | 11 => 181818
    | _ => 0
  | 4 => match j with
    | 6 => 181818
    | 7 => 363636
    | 8 => 1454545
    | 9 => 1454545
    | 10 => 363636
    | 11 => 181818
    | _ => 0
  | 5 => match j with
    | 6 => 181818
    | 7 => 363636
    | 8 => 1454545
    | 9 => 1454545
    | 10 => 363636
    | 11 => 181818
    | _ => 0
  | 8 => match j with
    | 9 => 4363636
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 C3 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12198 : checkList 12 csP12198 wtP12198 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 C3 C6` of degree 12. -/
def csP12199 : List Comp := [Comp.path 3, Comp.cycle 3, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12199 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 6 => 2000000
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | 10 => 2000000
    | 11 => 2000000
    | _ => 0
  | 4 => match j with
    | 6 => 2000000
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | 10 => 2000000
    | 11 => 2000000
    | _ => 0
  | 5 => match j with
    | 6 => 2000000
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | 10 => 2000000
    | 11 => 2000000
    | _ => 0
  | 6 => match j with
    | 7 => 4000000
    | 8 => 4000000
    | 10 => 4000000
    | 11 => 4000000
    | _ => 0
  | 7 => match j with
    | 8 => 4000000
    | 9 => 4000000
    | 11 => 4000000
    | _ => 0
  | 8 => match j with
    | 9 => 4000000
    | 10 => 4000000
    | _ => 0
  | 9 => match j with
    | 10 => 4000000
    | 11 => 4000000
    | _ => 0
  | 10 => match j with
    | 11 => 4000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 C3 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12199 : checkList 12 csP12199 wtP12199 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P4 P5` of degree 12. -/
def csP12200 : List Comp := [Comp.path 3, Comp.path 4, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12200 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 2045455
    | 4 => 227273
    | 5 => 227273
    | _ => 0
  | 1 => match j with
    | 2 => 2045455
    | 3 => 681818
    | 4 => 909091
    | 5 => 909091
    | 6 => 681818
    | 8 => 681818
    | 10 => 681818
    | _ => 0
  | 2 => match j with
    | 4 => 227273
    | 5 => 227273
    | _ => 0
  | 3 => match j with
    | 4 => 681818
    | _ => 0
  | 4 => match j with
    | 5 => 1136364
    | 8 => 340909
    | 10 => 340909
    | _ => 0
  | 5 => match j with
    | 6 => 681818
    | 8 => 340909
    | 10 => 340909
    | _ => 0
  | 7 => match j with
    | 8 => 909091
    | 9 => 909091
    | _ => 0
  | 8 => match j with
    | 9 => 1250000
    | 10 => 227273
    | _ => 0
  | 9 => match j with
    | 10 => 1250000
    | 11 => 909091
    | _ => 0
  | 10 => match j with
    | 11 => 909091
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P4 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12200 : checkList 12 csP12200 wtP12200 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P4 C5` of degree 12. -/
def csP12201 : List Comp := [Comp.path 3, Comp.path 4, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12201 (i j : ℕ) : ℕ :=
  match i with
  | 7 => match j with
    | 8 => 7142857
    | 9 => 2857143
    | 10 => 2857143
    | 11 => 7142857
    | _ => 0
  | 8 => match j with
    | 9 => 7142857
    | 10 => 2857143
    | 11 => 2857143
    | _ => 0
  | 9 => match j with
    | 10 => 7142857
    | 11 => 2857143
    | _ => 0
  | 10 => match j with
    | 11 => 7142857
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P4 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12201 : checkList 12 csP12201 wtP12201 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
