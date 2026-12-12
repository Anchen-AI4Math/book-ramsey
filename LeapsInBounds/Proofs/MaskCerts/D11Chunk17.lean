module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P3 C4 C4` of degree 11. -/
def csP11136 : List Comp := [Comp.path 3, Comp.cycle 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11136 (i j : ℕ) : ℕ :=
  match i with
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
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | 10 => 5000000
    | _ => 0
  | 9 => match j with
    | 10 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 C4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11136 : checkList 11 csP11136 wtP11136 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P8` of degree 11. -/
def csP11137 : List Comp := [Comp.path 3, Comp.path 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11137 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 1990521
    | 2 => 1895735
    | _ => 0
  | 1 => match j with
    | 2 => 1990521
    | 3 => 189573
    | 4 => 331754
    | 5 => 616114
    | 6 => 663507
    | 7 => 663507
    | 8 => 616114
    | 9 => 331754
    | 10 => 189573
    | _ => 0
  | 3 => match j with
    | 4 => 331754
    | 5 => 236967
    | 10 => 94787
    | _ => 0
  | 4 => match j with
    | 5 => 663507
    | 6 => 473934
    | 7 => 94787
    | 8 => 47393
    | _ => 0
  | 5 => match j with
    | 6 => 663507
    | 7 => 568720
    | 9 => 47393
    | _ => 0
  | 6 => match j with
    | 7 => 1137441
    | 8 => 568720
    | 9 => 94787
    | _ => 0
  | 7 => match j with
    | 8 => 663507
    | 9 => 473934
    | _ => 0
  | 8 => match j with
    | 9 => 663507
    | 10 => 236967
    | _ => 0
  | 9 => match j with
    | 10 => 331754
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11137 : checkList 11 csP11137 wtP11137 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 C8` of degree 11. -/
def csP11138 : List Comp := [Comp.path 3, Comp.cycle 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11138 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 5555556
    | 5 => 3333333
    | 6 => 1111111
    | 7 => 1111111
    | 8 => 1111111
    | 9 => 3333333
    | 10 => 5555556
    | _ => 0
  | 4 => match j with
    | 5 => 5555556
    | 6 => 3333333
    | 7 => 1111111
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 3333333
    | _ => 0
  | 5 => match j with
    | 6 => 5555556
    | 7 => 3333333
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 1111111
    | _ => 0
  | 6 => match j with
    | 7 => 5555556
    | 8 => 3333333
    | 9 => 1111111
    | 10 => 1111111
    | _ => 0
  | 7 => match j with
    | 8 => 5555556
    | 9 => 3333333
    | 10 => 1111111
    | _ => 0
  | 8 => match j with
    | 9 => 5555556
    | 10 => 3333333
    | _ => 0
  | 9 => match j with
    | 10 => 5555556
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 C8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11138 : checkList 11 csP11138 wtP11138 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 C3 P5` of degree 11. -/
def csP11139 : List Comp := [Comp.cycle 3, Comp.cycle 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11139 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 2857143
    | 4 => 2857143
    | 5 => 2857143
    | _ => 0
  | 1 => match j with
    | 3 => 2857143
    | 4 => 2857143
    | 5 => 2857143
    | _ => 0
  | 2 => match j with
    | 3 => 2857143
    | 4 => 2857143
    | 5 => 2857143
    | _ => 0
  | 6 => match j with
    | 7 => 7142857
    | _ => 0
  | 9 => match j with
    | 10 => 7142857
    | _ => 0
  | _ => 0

/- The reflected certificate of `C3 C3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11139 : checkList 11 csP11139 wtP11139 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 C3 C5` of degree 11. -/
def csP11140 : List Comp := [Comp.cycle 3, Comp.cycle 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11140 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 5000000
    | 4 => 5000000
    | 5 => 5000000
    | _ => 0
  | 1 => match j with
    | 3 => 5000000
    | 4 => 5000000
    | 5 => 5000000
    | _ => 0
  | 2 => match j with
    | 3 => 5000000
    | 4 => 5000000
    | 5 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 10 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | _ => 0
  | 9 => match j with
    | 10 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `C3 C3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11140 : checkList 11 csP11140 wtP11140 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 P4 P4` of degree 11. -/
def csP11141 : List Comp := [Comp.cycle 3, Comp.path 4, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11141 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 740741
    | 4 => 1851852
    | 5 => 1851852
    | 6 => 740741
    | 7 => 740741
    | 8 => 1851852
    | 9 => 1851852
    | 10 => 740741
    | _ => 0
  | 1 => match j with
    | 3 => 740741
    | 4 => 1851852
    | 5 => 1851852
    | 6 => 740741
    | 7 => 740741
    | 8 => 1851852
    | 9 => 1851852
    | 10 => 740741
    | _ => 0
  | 2 => match j with
    | 3 => 740741
    | 4 => 1851852
    | 5 => 1851852
    | 6 => 740741
    | 7 => 740741
    | 8 => 1851852
    | 9 => 1851852
    | 10 => 740741
    | _ => 0
  | 3 => match j with
    | 4 => 2222222
    | 5 => 2222222
    | _ => 0
  | 4 => match j with
    | 5 => 2962963
    | 6 => 2222222
    | _ => 0
  | 5 => match j with
    | 6 => 2222222
    | _ => 0
  | 7 => match j with
    | 8 => 2222222
    | 9 => 2222222
    | _ => 0
  | 8 => match j with
    | 9 => 2962963
    | 10 => 2222222
    | _ => 0
  | 9 => match j with
    | 10 => 2222222
    | _ => 0
  | _ => 0

/- The reflected certificate of `C3 P4 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11141 : checkList 11 csP11141 wtP11141 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 P4 C4` of degree 11. -/
def csP11142 : List Comp := [Comp.cycle 3, Comp.path 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11142 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 7 => 1111111
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 1111111
    | _ => 0
  | 1 => match j with
    | 7 => 1111111
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 1111111
    | _ => 0
  | 2 => match j with
    | 7 => 1111111
    | 8 => 1111111
    | 9 => 1111111
    | 10 => 1111111
    | _ => 0
  | 3 => match j with
    | 4 => 2222222
    | _ => 0
  | 5 => match j with
    | 6 => 2222222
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

/- The reflected certificate of `C3 P4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11142 : checkList 11 csP11142 wtP11142 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 C4 C4` of degree 11. -/
def csP11143 : List Comp := [Comp.cycle 3, Comp.cycle 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11143 (i j : ℕ) : ℕ :=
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
    | 4 => 2857143
    | 5 => 5714286
    | 6 => 2857143
    | _ => 0
  | 4 => match j with
    | 5 => 2857143
    | 6 => 5714286
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | _ => 0
  | 7 => match j with
    | 8 => 2857143
    | 9 => 5714286
    | 10 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | 10 => 5714286
    | _ => 0
  | 9 => match j with
    | 10 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `C3 C4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11143 : checkList 11 csP11143 wtP11143 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
