module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P2 C4 C6` of degree 12. -/
def csP12186 : List Comp := [Comp.path 2, Comp.cycle 4, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12186 (i j : ℕ) : ℕ :=
  match i with
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 10 => 5000000
    | 11 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | 11 => 5000000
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

/- The reflected certificate of `P2 C4 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12186 : checkList 12 csP12186 wtP12186 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P5 P5` of degree 12. -/
def csP12187 : List Comp := [Comp.path 2, Comp.path 5, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12187 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 2758621
    | 3 => 344828
    | 5 => 344828
    | 8 => 344828
    | 10 => 344828
    | _ => 0
  | 1 => match j with
    | 3 => 344828
    | 5 => 344828
    | 8 => 344828
    | 10 => 344828
    | _ => 0
  | 2 => match j with
    | 3 => 1724138
    | 4 => 1379310
    | _ => 0
  | 3 => match j with
    | 4 => 2413793
    | 5 => 1379310
    | _ => 0
  | 4 => match j with
    | 5 => 2413793
    | 6 => 1379310
    | _ => 0
  | 5 => match j with
    | 6 => 1724138
    | _ => 0
  | 7 => match j with
    | 8 => 1724138
    | 9 => 1379310
    | _ => 0
  | 8 => match j with
    | 9 => 2413793
    | 10 => 1379310
    | _ => 0
  | 9 => match j with
    | 10 => 2413793
    | 11 => 1379310
    | _ => 0
  | 10 => match j with
    | 11 => 1724138
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P5 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12187 : checkList 12 csP12187 wtP12187 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P5 C5` of degree 12. -/
def csP12188 : List Comp := [Comp.path 2, Comp.path 5, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12188 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P2 P5 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12188 : checkList 12 csP12188 wtP12188 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C5 C5` of degree 12. -/
def csP12189 : List Comp := [Comp.path 2, Comp.cycle 5, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12189 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 5000000
    | 4 => 5000000
    | 5 => 5000000
    | 6 => 5000000
    | _ => 0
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
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | 10 => 5000000
    | 11 => 5000000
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

/- The reflected certificate of `P2 C5 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12189 : checkList 12 csP12189 wtP12189 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P10` of degree 12. -/
def csP12190 : List Comp := [Comp.path 2, Comp.path 10]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12190 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 2187500
    | 2 => 1015625
    | 3 => 1015625
    | 4 => 468750
    | 9 => 468750
    | 10 => 1015625
    | 11 => 1015625
    | _ => 0
  | 1 => match j with
    | 2 => 1015625
    | 3 => 1015625
    | 4 => 468750
    | 9 => 468750
    | 10 => 1015625
    | 11 => 1015625
    | _ => 0
  | 2 => match j with
    | 3 => 1093750
    | 4 => 468750
    | _ => 0
  | 3 => match j with
    | 4 => 937500
    | 5 => 312500
    | 8 => 312500
    | 10 => 468750
    | _ => 0
  | 4 => match j with
    | 5 => 781250
    | 6 => 468750
    | _ => 0
  | 5 => match j with
    | 6 => 312500
    | 10 => 312500
    | _ => 0
  | 6 => match j with
    | 7 => 156250
    | _ => 0
  | 7 => match j with
    | 8 => 312500
    | 9 => 468750
    | _ => 0
  | 8 => match j with
    | 9 => 781250
    | 10 => 312500
    | _ => 0
  | 9 => match j with
    | 10 => 937500
    | 11 => 468750
    | _ => 0
  | 10 => match j with
    | 11 => 1093750
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P10`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12190 : checkList 12 csP12190 wtP12190 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 C10` of degree 12. -/
def csP12191 : List Comp := [Comp.path 2, Comp.cycle 10]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12191 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 2 => 204082
    | 3 => 204082
    | 4 => 204082
    | 5 => 204082
    | 6 => 204082
    | 7 => 204082
    | 8 => 204082
    | 9 => 204082
    | 10 => 204082
    | 11 => 204082
    | _ => 0
  | 1 => match j with
    | 2 => 204082
    | 3 => 204082
    | 4 => 204082
    | 5 => 204082
    | 6 => 204082
    | 7 => 204082
    | 8 => 204082
    | 9 => 204082
    | 10 => 204082
    | 11 => 204082
    | _ => 0
  | 2 => match j with
    | 3 => 5408163
    | 4 => 3163265
    | 5 => 1224490
    | 6 => 1224490
    | 7 => 1224490
    | 8 => 1224490
    | 9 => 1224490
    | 10 => 3163265
    | 11 => 5408163
    | _ => 0
  | 3 => match j with
    | 4 => 5408163
    | 5 => 3163265
    | 6 => 1224490
    | 7 => 1224490
    | 8 => 1224490
    | 9 => 1224490
    | 10 => 1224490
    | 11 => 3163265
    | _ => 0
  | 4 => match j with
    | 5 => 5408163
    | 6 => 3163265
    | 7 => 1224490
    | 8 => 1224490
    | 9 => 1224490
    | 10 => 1224490
    | 11 => 1224490
    | _ => 0
  | 5 => match j with
    | 6 => 5408163
    | 7 => 3163265
    | 8 => 1224490
    | 9 => 1224490
    | 10 => 1224490
    | 11 => 1224490
    | _ => 0
  | 6 => match j with
    | 7 => 5408163
    | 8 => 3163265
    | 9 => 1224490
    | 10 => 1224490
    | 11 => 1224490
    | _ => 0
  | 7 => match j with
    | 8 => 5408163
    | 9 => 3163265
    | 10 => 1224490
    | 11 => 1224490
    | _ => 0
  | 8 => match j with
    | 9 => 5408163
    | 10 => 3163265
    | 11 => 1224490
    | _ => 0
  | 9 => match j with
    | 10 => 5408163
    | 11 => 3163265
    | _ => 0
  | 10 => match j with
    | 11 => 5408163
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 C10`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12191 : checkList 12 csP12191 wtP12191 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P3 P3 P3` of degree 12. -/
def csP12192 : List Comp := [Comp.path 3, Comp.path 3, Comp.path 3, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12192 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 6000000
    | _ => 0
  | 1 => match j with
    | 2 => 6000000
    | 4 => 4000000
    | 7 => 4000000
    | 10 => 4000000
    | _ => 0
  | 3 => match j with
    | 4 => 6000000
    | _ => 0
  | 4 => match j with
    | 5 => 6000000
    | 7 => 4000000
    | 10 => 4000000
    | _ => 0
  | 6 => match j with
    | 7 => 6000000
    | _ => 0
  | 7 => match j with
    | 8 => 6000000
    | 10 => 4000000
    | _ => 0
  | 9 => match j with
    | 10 => 6000000
    | _ => 0
  | 10 => match j with
    | 11 => 6000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P3 P3 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12192 : checkList 12 csP12192 wtP12192 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P3 P3 C3` of degree 12. -/
def csP12193 : List Comp := [Comp.path 3, Comp.path 3, Comp.path 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12193 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 5000000
    | 9 => 1666667
    | 10 => 1666667
    | 11 => 1666667
    | _ => 0
  | 1 => match j with
    | 2 => 5000000
    | 9 => 3333333
    | 10 => 3333333
    | 11 => 3333333
    | _ => 0
  | 2 => match j with
    | 9 => 1666667
    | 10 => 1666667
    | 11 => 1666667
    | _ => 0
  | 3 => match j with
    | 4 => 5000000
    | 9 => 1666667
    | 10 => 1666667
    | 11 => 1666667
    | _ => 0
  | 4 => match j with
    | 5 => 5000000
    | 9 => 3333333
    | 10 => 3333333
    | 11 => 3333333
    | _ => 0
  | 5 => match j with
    | 9 => 1666667
    | 10 => 1666667
    | 11 => 1666667
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 9 => 1666667
    | 10 => 1666667
    | 11 => 1666667
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 3333333
    | 10 => 3333333
    | 11 => 3333333
    | _ => 0
  | 8 => match j with
    | 9 => 1666667
    | 10 => 1666667
    | 11 => 1666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P3 P3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12193 : checkList 12 csP12193 wtP12193 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
