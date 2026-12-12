module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P3 P3 P5` of degree 12. -/
def csP12130 : List Comp := [Comp.path 1, Comp.path 3, Comp.path 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12130 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 1000000
    | _ => 0
  | 2 => match j with
    | 3 => 1000000
    | 5 => 3000000
    | 7 => 250000
    | 8 => 250000
    | 10 => 250000
    | 11 => 250000
    | _ => 0
  | 4 => match j with
    | 5 => 1000000
    | _ => 0
  | 5 => match j with
    | 6 => 1000000
    | 7 => 250000
    | 8 => 250000
    | 10 => 250000
    | 11 => 250000
    | _ => 0
  | 7 => match j with
    | 8 => 1500000
    | 9 => 1000000
    | _ => 0
  | 8 => match j with
    | 9 => 1000000
    | 10 => 2000000
    | _ => 0
  | 9 => match j with
    | 10 => 1000000
    | 11 => 1000000
    | _ => 0
  | 10 => match j with
    | 11 => 1500000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 P3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12130 : checkList 12 csP12130 wtP12130 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 P3 C5` of degree 12. -/
def csP12131 : List Comp := [Comp.path 1, Comp.path 3, Comp.path 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12131 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P3 P3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12131 : checkList 12 csP12131 wtP12131 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 C3 P5` of degree 12. -/
def csP12132 : List Comp := [Comp.path 1, Comp.path 3, Comp.cycle 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12132 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 6666667
    | _ => 0
  | 2 => match j with
    | 3 => 6666667
    | 4 => 2222222
    | 5 => 2222222
    | 6 => 2222222
    | _ => 0
  | 7 => match j with
    | 9 => 1111111
    | _ => 0
  | 9 => match j with
    | 11 => 1111111
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 C3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12132 : checkList 12 csP12132 wtP12132 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 C3 C5` of degree 12. -/
def csP12133 : List Comp := [Comp.path 1, Comp.path 3, Comp.cycle 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12133 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 5 => match j with
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 6 => match j with
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 7 => match j with
    | 8 => 7500000
    | 11 => 7500000
    | _ => 0
  | 8 => match j with
    | 9 => 7500000
    | _ => 0
  | 9 => match j with
    | 10 => 7500000
    | _ => 0
  | 10 => match j with
    | 11 => 7500000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 C3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12133 : checkList 12 csP12133 wtP12133 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 P4 P4` of degree 12. -/
def csP12134 : List Comp := [Comp.path 1, Comp.path 3, Comp.path 4, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12134 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 4102564
    | _ => 0
  | 2 => match j with
    | 3 => 4102564
    | 5 => 1025641
    | 6 => 1025641
    | 9 => 1025641
    | 10 => 1025641
    | _ => 0
  | 4 => match j with
    | 5 => 1794872
    | 7 => 512821
    | 8 => 512821
    | 9 => 512821
    | 10 => 512821
    | 11 => 512821
    | _ => 0
  | 5 => match j with
    | 6 => 1538462
    | 8 => 512821
    | 9 => 512821
    | 10 => 512821
    | 11 => 512821
    | _ => 0
  | 6 => match j with
    | 7 => 1794872
    | 8 => 512821
    | 9 => 512821
    | 10 => 512821
    | 11 => 512821
    | _ => 0
  | 7 => match j with
    | 8 => 512821
    | 9 => 512821
    | 10 => 512821
    | 11 => 512821
    | _ => 0
  | 8 => match j with
    | 9 => 1794872
    | 11 => 512821
    | _ => 0
  | 9 => match j with
    | 10 => 1538462
    | _ => 0
  | 10 => match j with
    | 11 => 1794872
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 P4 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12134 : checkList 12 csP12134 wtP12134 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 P4 C4` of degree 12. -/
def csP12135 : List Comp := [Comp.path 1, Comp.path 3, Comp.path 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12135 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 4 => 1111111
    | 7 => 1111111
    | _ => 0
  | 4 => match j with
    | 5 => 1111111
    | _ => 0
  | 5 => match j with
    | 6 => 2222222
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 1111111
    | 11 => 1111111
    | _ => 0
  | 6 => match j with
    | 7 => 1111111
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 1111111
    | 11 => 1111111
    | _ => 0
  | 8 => match j with
    | 9 => 2222222
    | 10 => 2222222
    | 11 => 2222222
    | _ => 0
  | 9 => match j with
    | 10 => 2222222
    | 11 => 2222222
    | _ => 0
  | 10 => match j with
    | 11 => 2222222
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 P4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12135 : checkList 12 csP12135 wtP12135 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 C4 C4` of degree 12. -/
def csP12136 : List Comp := [Comp.path 1, Comp.path 3, Comp.cycle 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12136 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 3333333
    | 6 => 6666667
    | 7 => 3333333
    | _ => 0
  | 5 => match j with
    | 6 => 3333333
    | 7 => 6666667
    | _ => 0
  | 6 => match j with
    | 7 => 3333333
    | _ => 0
  | 8 => match j with
    | 9 => 3333333
    | 10 => 6666667
    | 11 => 3333333
    | _ => 0
  | 9 => match j with
    | 10 => 3333333
    | 11 => 6666667
    | _ => 0
  | 10 => match j with
    | 11 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 C4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12136 : checkList 12 csP12136 wtP12136 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 P8` of degree 12. -/
def csP12137 : List Comp := [Comp.path 1, Comp.path 3, Comp.path 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12137 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 2666667
    | _ => 0
  | 2 => match j with
    | 3 => 2666667
    | 4 => 1333333
    | 5 => 1333333
    | 10 => 1333333
    | 11 => 1333333
    | _ => 0
  | 4 => match j with
    | 5 => 1333333
    | _ => 0
  | 5 => match j with
    | 6 => 666667
    | 7 => 666667
    | _ => 0
  | 6 => match j with
    | 8 => 666667
    | _ => 0
  | 7 => match j with
    | 8 => 1333333
    | 9 => 666667
    | _ => 0
  | 8 => match j with
    | 10 => 666667
    | _ => 0
  | 9 => match j with
    | 10 => 666667
    | _ => 0
  | 10 => match j with
    | 11 => 1333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 P8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12137 : checkList 12 csP12137 wtP12137 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
