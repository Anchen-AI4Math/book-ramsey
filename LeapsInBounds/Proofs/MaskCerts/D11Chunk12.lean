module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 C3 C7` of degree 11. -/
def csP11096 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11096 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 4 => 1034483
    | 5 => 1034483
    | 6 => 1034483
    | 7 => 1034483
    | 8 => 1034483
    | 9 => 1034483
    | 10 => 1034483
    | _ => 0
  | 2 => match j with
    | 4 => 1034483
    | 5 => 1034483
    | 6 => 1034483
    | 7 => 1034483
    | 8 => 1034483
    | 9 => 1034483
    | 10 => 1034483
    | _ => 0
  | 3 => match j with
    | 4 => 1034483
    | 5 => 1034483
    | 6 => 1034483
    | 7 => 1034483
    | 8 => 1034483
    | 9 => 1034483
    | 10 => 1034483
    | _ => 0
  | 4 => match j with
    | 5 => 5172414
    | 6 => 3793103
    | 9 => 3793103
    | 10 => 5172414
    | _ => 0
  | 5 => match j with
    | 6 => 5172414
    | 7 => 3793103
    | 10 => 3793103
    | _ => 0
  | 6 => match j with
    | 7 => 5172414
    | 8 => 3793103
    | _ => 0
  | 7 => match j with
    | 8 => 5172414
    | 9 => 3793103
    | _ => 0
  | 8 => match j with
    | 9 => 5172414
    | 10 => 3793103
    | _ => 0
  | 9 => match j with
    | 10 => 5172414
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C3 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11096 : checkList 11 csP11096 wtP11096 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P4 P6` of degree 11. -/
def csP11097 : List Comp := [Comp.path 1, Comp.path 4, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11097 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 980392
    | 3 => 980392
    | _ => 0
  | 2 => match j with
    | 3 => 1568627
    | 4 => 980392
    | 6 => 392157
    | 7 => 196078
    | 8 => 196078
    | 9 => 392157
    | _ => 0
  | 3 => match j with
    | 4 => 980392
    | 6 => 392157
    | 7 => 196078
    | 8 => 196078
    | 9 => 392157
    | _ => 0
  | 5 => match j with
    | 6 => 1176471
    | 7 => 1176471
    | _ => 0
  | 6 => match j with
    | 7 => 1568627
    | 8 => 392157
    | 9 => 784314
    | _ => 0
  | 7 => match j with
    | 8 => 784314
    | 9 => 392157
    | _ => 0
  | 8 => match j with
    | 9 => 1568627
    | 10 => 1176471
    | _ => 0
  | 9 => match j with
    | 10 => 1176471
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P4 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11097 : checkList 11 csP11097 wtP11097 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P4 C6` of degree 11. -/
def csP11098 : List Comp := [Comp.path 1, Comp.path 4, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11098 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 4545455
    | 7 => 3636364
    | 8 => 1818182
    | 9 => 3636364
    | 10 => 4545455
    | _ => 0
  | 6 => match j with
    | 7 => 4545455
    | 8 => 3636364
    | 9 => 1818182
    | 10 => 3636364
    | _ => 0
  | 7 => match j with
    | 8 => 4545455
    | 9 => 3636364
    | 10 => 1818182
    | _ => 0
  | 8 => match j with
    | 9 => 4545455
    | 10 => 3636364
    | _ => 0
  | 9 => match j with
    | 10 => 4545455
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P4 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11098 : checkList 11 csP11098 wtP11098 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C4 P6` of degree 11. -/
def csP11099 : List Comp := [Comp.path 1, Comp.cycle 4, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11099 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 5000000
    | 3 => 5000000
    | 4 => 5000000
    | _ => 0
  | 2 => match j with
    | 3 => 5000000
    | 4 => 5000000
    | _ => 0
  | 3 => match j with
    | 4 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C4 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11099 : checkList 11 csP11099 wtP11099 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C4 C6` of degree 11. -/
def csP11100 : List Comp := [Comp.path 1, Comp.cycle 4, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11100 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 5000000
    | 7 => 5000000
    | 9 => 5000000
    | 10 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 10 => 5000000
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
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C4 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11100 : checkList 11 csP11100 wtP11100 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P5 P5` of degree 11. -/
def csP11101 : List Comp := [Comp.path 1, Comp.path 5, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11101 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 2222222
    | 3 => 2222222
    | _ => 0
  | 2 => match j with
    | 3 => 2777778
    | 4 => 1111111
    | 7 => 1111111
    | 8 => 555556
    | 9 => 1111111
    | _ => 0
  | 3 => match j with
    | 4 => 2777778
    | 5 => 2222222
    | 7 => 555556
    | 9 => 555556
    | _ => 0
  | 4 => match j with
    | 5 => 2222222
    | 7 => 1111111
    | 8 => 555556
    | 9 => 1111111
    | _ => 0
  | 6 => match j with
    | 7 => 2222222
    | 8 => 2222222
    | _ => 0
  | 7 => match j with
    | 8 => 2777778
    | 9 => 1111111
    | _ => 0
  | 8 => match j with
    | 9 => 2777778
    | 10 => 2222222
    | _ => 0
  | 9 => match j with
    | 10 => 2222222
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P5 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11101 : checkList 11 csP11101 wtP11101 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P5 C5` of degree 11. -/
def csP11102 : List Comp := [Comp.path 1, Comp.path 5, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11102 (i j : ℕ) : ℕ :=
  match i with
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | 10 => 5000000
    | _ => 0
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

/- The reflected certificate of `P1 P5 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11102 : checkList 11 csP11102 wtP11102 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C5 C5` of degree 11. -/
def csP11103 : List Comp := [Comp.path 1, Comp.cycle 5, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11103 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 4444444
    | 3 => 5555556
    | 4 => 5555556
    | 5 => 4444444
    | _ => 0
  | 2 => match j with
    | 3 => 4444444
    | 4 => 5555556
    | 5 => 5555556
    | _ => 0
  | 3 => match j with
    | 4 => 4444444
    | 5 => 5555556
    | _ => 0
  | 4 => match j with
    | 5 => 4444444
    | _ => 0
  | 6 => match j with
    | 7 => 4444444
    | 8 => 5555556
    | 9 => 5555556
    | 10 => 4444444
    | _ => 0
  | 7 => match j with
    | 8 => 4444444
    | 9 => 5555556
    | 10 => 5555556
    | _ => 0
  | 8 => match j with
    | 9 => 4444444
    | 10 => 5555556
    | _ => 0
  | 9 => match j with
    | 10 => 4444444
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C5 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11103 : checkList 11 csP11103 wtP11103 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
