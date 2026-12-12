module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P3 C4 P5` of degree 12. -/
def csP12202 : List Comp := [Comp.path 3, Comp.cycle 4, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12202 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 6666667
    | 5 => 3333333
    | 6 => 6666667
    | _ => 0
  | 4 => match j with
    | 5 => 6666667
    | 6 => 3333333
    | _ => 0
  | 5 => match j with
    | 6 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 C4 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12202 : checkList 12 csP12202 wtP12202 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 C4 C5` of degree 12. -/
def csP12203 : List Comp := [Comp.path 3, Comp.cycle 4, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12203 (i j : ℕ) : ℕ :=
  match i with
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

/- The reflected certificate of `P3 C4 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12203 : checkList 12 csP12203 wtP12203 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P9` of degree 12. -/
def csP12204 : List Comp := [Comp.path 3, Comp.path 9]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12204 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 2190923
    | 3 => 234742
    | 4 => 547731
    | 10 => 547731
    | 11 => 234742
    | _ => 0
  | 1 => match j with
    | 2 => 2190923
    | 3 => 485133
    | 4 => 1126761
    | 5 => 532081
    | 6 => 594679
    | 7 => 31299
    | 8 => 594679
    | 9 => 532081
    | 10 => 1126761
    | 11 => 485133
    | _ => 0
  | 2 => match j with
    | 3 => 234742
    | 4 => 547731
    | 10 => 547731
    | 11 => 234742
    | _ => 0
  | 3 => match j with
    | 4 => 1173709
    | 5 => 391236
    | _ => 0
  | 4 => match j with
    | 5 => 938967
    | 7 => 78247
    | _ => 0
  | 5 => match j with
    | 6 => 500782
    | 7 => 547731
    | _ => 0
  | 6 => match j with
    | 7 => 625978
    | _ => 0
  | 7 => match j with
    | 8 => 625978
    | 9 => 547731
    | 10 => 78247
    | _ => 0
  | 8 => match j with
    | 9 => 500782
    | _ => 0
  | 9 => match j with
    | 10 => 938967
    | 11 => 391236
    | _ => 0
  | 10 => match j with
    | 11 => 1173709
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P9`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12204 : checkList 12 csP12204 wtP12204 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 C9` of degree 12. -/
def csP12205 : List Comp := [Comp.path 3, Comp.cycle 9]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12205 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 6153846
    | 5 => 3846154
    | 10 => 3846154
    | 11 => 6153846
    | _ => 0
  | 4 => match j with
    | 5 => 6153846
    | 6 => 3846154
    | 11 => 3846154
    | _ => 0
  | 5 => match j with
    | 6 => 6153846
    | 7 => 3846154
    | _ => 0
  | 6 => match j with
    | 7 => 6153846
    | 8 => 3846154
    | _ => 0
  | 7 => match j with
    | 8 => 6153846
    | 9 => 3846154
    | _ => 0
  | 8 => match j with
    | 9 => 6153846
    | 10 => 3846154
    | _ => 0
  | 9 => match j with
    | 10 => 6153846
    | 11 => 3846154
    | _ => 0
  | 10 => match j with
    | 11 => 6153846
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 C9`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12205 : checkList 12 csP12205 wtP12205 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 C3 P6` of degree 12. -/
def csP12207 : List Comp := [Comp.cycle 3, Comp.cycle 3, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12207 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 10000000
    | 4 => 10000000
    | 5 => 10000000
    | _ => 0
  | 1 => match j with
    | 3 => 10000000
    | 4 => 10000000
    | 5 => 10000000
    | _ => 0
  | 2 => match j with
    | 3 => 10000000
    | 4 => 10000000
    | 5 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `C3 C3 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12207 : checkList 12 csP12207 wtP12207 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 C3 C6` of degree 12. -/
def csP12208 : List Comp := [Comp.cycle 3, Comp.cycle 3, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12208 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 10000000
    | 4 => 10000000
    | 5 => 10000000
    | _ => 0
  | 1 => match j with
    | 3 => 10000000
    | 4 => 10000000
    | 5 => 10000000
    | _ => 0
  | 2 => match j with
    | 3 => 10000000
    | 4 => 10000000
    | 5 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `C3 C3 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12208 : checkList 12 csP12208 wtP12208 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 P4 P5` of degree 12. -/
def csP12209 : List Comp := [Comp.cycle 3, Comp.path 4, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12209 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 888889
    | 4 => 444444
    | 5 => 444444
    | 6 => 888889
    | 8 => 888889
    | 10 => 888889
    | _ => 0
  | 1 => match j with
    | 3 => 888889
    | 4 => 444444
    | 5 => 444444
    | 6 => 888889
    | 8 => 888889
    | 10 => 888889
    | _ => 0
  | 2 => match j with
    | 3 => 888889
    | 4 => 444444
    | 5 => 444444
    | 6 => 888889
    | 8 => 888889
    | 10 => 888889
    | _ => 0
  | 3 => match j with
    | 4 => 1777778
    | _ => 0
  | 4 => match j with
    | 5 => 888889
    | 7 => 666667
    | 11 => 666667
    | _ => 0
  | 5 => match j with
    | 6 => 1777778
    | 7 => 666667
    | 11 => 666667
    | _ => 0
  | 7 => match j with
    | 8 => 1777778
    | 9 => 1777778
    | _ => 0
  | 8 => match j with
    | 9 => 888889
    | _ => 0
  | 9 => match j with
    | 10 => 888889
    | 11 => 1777778
    | _ => 0
  | 10 => match j with
    | 11 => 1777778
    | _ => 0
  | _ => 0

/- The reflected certificate of `C3 P4 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12209 : checkList 12 csP12209 wtP12209 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 P4 C5` of degree 12. -/
def csP12210 : List Comp := [Comp.cycle 3, Comp.path 4, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12210 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 1 => match j with
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 2 => match j with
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

/- The reflected certificate of `C3 P4 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12210 : checkList 12 csP12210 wtP12210 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
