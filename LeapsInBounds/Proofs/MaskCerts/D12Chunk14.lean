module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P4 C8` of degree 12. -/
def csP12219 : List Comp := [Comp.path 4, Comp.cycle 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12219 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 6363636
    | 6 => 3636364
    | 10 => 3636364
    | 11 => 6363636
    | _ => 0
  | 5 => match j with
    | 6 => 6363636
    | 7 => 3636364
    | 11 => 3636364
    | _ => 0
  | 6 => match j with
    | 7 => 6363636
    | 8 => 3636364
    | _ => 0
  | 7 => match j with
    | 8 => 6363636
    | 9 => 3636364
    | _ => 0
  | 8 => match j with
    | 9 => 6363636
    | 10 => 3636364
    | _ => 0
  | 9 => match j with
    | 10 => 6363636
    | 11 => 3636364
    | _ => 0
  | 10 => match j with
    | 11 => 6363636
    | _ => 0
  | _ => 0

/- The reflected certificate of `P4 C8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12219 : checkList 12 csP12219 wtP12219 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C4 C4 C4` of degree 12. -/
def csP12220 : List Comp := [Comp.cycle 4, Comp.cycle 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12220 (i j : ℕ) : ℕ :=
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
  | 4 => match j with
    | 5 => 5000000
    | 6 => 5000000
    | 7 => 5000000
    | _ => 0
  | 5 => match j with
    | 6 => 5000000
    | 7 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | 10 => 5000000
    | 11 => 5000000
    | _ => 0
  | 9 => match j with
    | 10 => 5000000
    | 11 => 5000000
    | _ => 0
  | 10 => match j with
    | 11 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `C4 C4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12220 : checkList 12 csP12220 wtP12220 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C4 P8` of degree 12. -/
def csP12221 : List Comp := [Comp.cycle 4, Comp.path 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12221 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 1739130
    | 2 => 3043478
    | 3 => 1739130
    | 4 => 652174
    | 5 => 652174
    | 10 => 652174
    | 11 => 652174
    | _ => 0
  | 1 => match j with
    | 2 => 1739130
    | 3 => 3043478
    | 4 => 652174
    | 5 => 652174
    | 10 => 652174
    | 11 => 652174
    | _ => 0
  | 2 => match j with
    | 3 => 1739130
    | 4 => 652174
    | 5 => 652174
    | 10 => 652174
    | 11 => 652174
    | _ => 0
  | 3 => match j with
    | 4 => 652174
    | 5 => 652174
    | 10 => 652174
    | 11 => 652174
    | _ => 0
  | 4 => match j with
    | 5 => 2608696
    | _ => 0
  | 6 => match j with
    | 8 => 1304348
    | _ => 0
  | 7 => match j with
    | 9 => 1304348
    | _ => 0
  | 10 => match j with
    | 11 => 2608696
    | _ => 0
  | _ => 0

/- The reflected certificate of `C4 P8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12221 : checkList 12 csP12221 wtP12221 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C4 C8` of degree 12. -/
def csP12222 : List Comp := [Comp.cycle 4, Comp.cycle 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12222 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 3333333
    | 2 => 6666667
    | 3 => 3333333
    | _ => 0
  | 1 => match j with
    | 2 => 3333333
    | 3 => 6666667
    | _ => 0
  | 2 => match j with
    | 3 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `C4 C8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12222 : checkList 12 csP12222 wtP12222 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P5 P7` of degree 12. -/
def csP12223 : List Comp := [Comp.path 5, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12223 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 1785714
    | 2 => 1785714
    | _ => 0
  | 1 => match j with
    | 2 => 1964286
    | 3 => 714286
    | 5 => 446429
    | 6 => 714286
    | 7 => 89286
    | 9 => 89286
    | 10 => 714286
    | 11 => 446429
    | _ => 0
  | 2 => match j with
    | 3 => 1964286
    | 4 => 1785714
    | 6 => 178571
    | 10 => 178571
    | _ => 0
  | 3 => match j with
    | 4 => 1785714
    | 5 => 446429
    | 6 => 714286
    | 7 => 89286
    | 9 => 89286
    | 10 => 714286
    | 11 => 446429
    | _ => 0
  | 5 => match j with
    | 6 => 982143
    | 7 => 535714
    | _ => 0
  | 6 => match j with
    | 7 => 625000
    | 8 => 178571
    | _ => 0
  | 8 => match j with
    | 10 => 178571
    | _ => 0
  | 9 => match j with
    | 10 => 625000
    | 11 => 535714
    | _ => 0
  | 10 => match j with
    | 11 => 982143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P5 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12223 : checkList 12 csP12223 wtP12223 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P5 C7` of degree 12. -/
def csP12224 : List Comp := [Comp.path 5, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12224 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 1200000
    | 5 => 200000
    | 6 => 200000
    | 7 => 200000
    | 8 => 200000
    | 9 => 200000
    | 10 => 200000
    | 11 => 200000
    | _ => 0
  | 1 => match j with
    | 2 => 1200000
    | 5 => 200000
    | 6 => 200000
    | 7 => 200000
    | 8 => 200000
    | 9 => 200000
    | 10 => 200000
    | 11 => 200000
    | _ => 0
  | 2 => match j with
    | 3 => 1200000
    | 5 => 400000
    | 6 => 400000
    | 7 => 400000
    | 8 => 400000
    | 9 => 400000
    | 10 => 400000
    | 11 => 400000
    | _ => 0
  | 3 => match j with
    | 4 => 1200000
    | 5 => 200000
    | 6 => 200000
    | 7 => 200000
    | 8 => 200000
    | 9 => 200000
    | 10 => 200000
    | 11 => 200000
    | _ => 0
  | 4 => match j with
    | 5 => 200000
    | 6 => 200000
    | 7 => 200000
    | 8 => 200000
    | 9 => 200000
    | 10 => 200000
    | 11 => 200000
    | _ => 0
  | 5 => match j with
    | 6 => 4000000
    | 7 => 2800000
    | 10 => 2800000
    | 11 => 4000000
    | _ => 0
  | 6 => match j with
    | 7 => 4000000
    | 8 => 2800000
    | 11 => 2800000
    | _ => 0
  | 7 => match j with
    | 8 => 4000000
    | 9 => 2800000
    | _ => 0
  | 8 => match j with
    | 9 => 4000000
    | 10 => 2800000
    | _ => 0
  | 9 => match j with
    | 10 => 4000000
    | 11 => 2800000
    | _ => 0
  | 10 => match j with
    | 11 => 4000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P5 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12224 : checkList 12 csP12224 wtP12224 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C5 P7` of degree 12. -/
def csP12225 : List Comp := [Comp.cycle 5, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12225 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 7142857
    | 2 => 2857143
    | 3 => 2857143
    | 4 => 7142857
    | _ => 0
  | 1 => match j with
    | 2 => 7142857
    | 3 => 2857143
    | 4 => 2857143
    | _ => 0
  | 2 => match j with
    | 3 => 7142857
    | 4 => 2857143
    | _ => 0
  | 3 => match j with
    | 4 => 7142857
    | _ => 0
  | _ => 0

/- The reflected certificate of `C5 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12225 : checkList 12 csP12225 wtP12225 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C5 C7` of degree 12. -/
def csP12226 : List Comp := [Comp.cycle 5, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12226 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 5000000
    | 7 => 5000000
    | 10 => 5000000
    | 11 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 11 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | 10 => 5000000
    | _ => 0
  | 9 => match j with
    | 10 => 5000000
    | 11 => 5000000
    | _ => 0
  | 10 => match j with
    | 11 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `C5 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12226 : checkList 12 csP12226 wtP12226 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
