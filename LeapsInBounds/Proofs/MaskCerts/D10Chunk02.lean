module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P1 P2 P3 C3` of degree 10. -/
def csP10033 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10033 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 4000000
    | 6 => 4000000
    | _ => 0
  | 5 => match j with
    | 6 => 4000000
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 P3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10033 : checkList 10 csP10033 wtP10033 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 C3 C3` of degree 10. -/
def csP10034 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10034 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 8333333
    | _ => 0
  | 4 => match j with
    | 7 => 1666667
    | 8 => 1666667
    | 9 => 1666667
    | _ => 0
  | 5 => match j with
    | 7 => 1666667
    | 8 => 1666667
    | 9 => 1666667
    | _ => 0
  | 6 => match j with
    | 7 => 1666667
    | 8 => 1666667
    | 9 => 1666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10034 : checkList 10 csP10034 wtP10034 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 P6` of degree 10. -/
def csP10035 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10035 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 1428571
    | 6 => 1428571
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 6 => match j with
    | 7 => 1428571
    | 8 => 1428571
    | _ => 0
  | 7 => match j with
    | 8 => 2857143
    | 9 => 1428571
    | _ => 0
  | 8 => match j with
    | 9 => 1428571
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10035 : checkList 10 csP10035 wtP10035 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 C6` of degree 10. -/
def csP10036 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10036 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 5000000
    | 6 => 3333333
    | 7 => 1666667
    | 8 => 3333333
    | 9 => 5000000
    | _ => 0
  | 5 => match j with
    | 6 => 5000000
    | 7 => 3333333
    | 8 => 1666667
    | 9 => 3333333
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 3333333
    | 9 => 1666667
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 3333333
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10036 : checkList 10 csP10036 wtP10036 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P3 P5` of degree 10. -/
def csP10037 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10037 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 1818182
    | 4 => 1818182
    | _ => 0
  | 3 => match j with
    | 4 => 1818182
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | _ => 0
  | 5 => match j with
    | 6 => 909091
    | 7 => 909091
    | _ => 0
  | 6 => match j with
    | 7 => 1818182
    | 8 => 909091
    | _ => 0
  | 7 => match j with
    | 8 => 1818182
    | 9 => 909091
    | _ => 0
  | 8 => match j with
    | 9 => 909091
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10037 : checkList 10 csP10037 wtP10037 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P3 C5` of degree 10. -/
def csP10038 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10038 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 5000000
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10038 : checkList 10 csP10038 wtP10038 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 C3 P5` of degree 10. -/
def csP10039 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10039 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 6 => 1428571
    | 8 => 1428571
    | _ => 0
  | 3 => match j with
    | 6 => 1428571
    | 8 => 1428571
    | _ => 0
  | 4 => match j with
    | 6 => 1428571
    | 8 => 1428571
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | 7 => 2857143
    | _ => 0
  | 6 => match j with
    | 7 => 2857143
    | _ => 0
  | 7 => match j with
    | 8 => 2857143
    | 9 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 C3 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10039 : checkList 10 csP10039 wtP10039 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 C3 C5` of degree 10. -/
def csP10040 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10040 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 5000000
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 C3 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10040 : checkList 10 csP10040 wtP10040 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P4 P4` of degree 10. -/
def csP10041 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 4, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10041 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 2 => 1034483
    | 3 => 1839080
    | 4 => 1839080
    | 5 => 229885
    | 6 => 229885
    | 7 => 459770
    | 8 => 459770
    | 9 => 229885
    | _ => 0
  | 3 => match j with
    | 4 => 3678161
    | 5 => 1839080
    | 6 => 459770
    | 7 => 919540
    | 8 => 919540
    | 9 => 459770
    | _ => 0
  | 4 => match j with
    | 5 => 1839080
    | 6 => 459770
    | 7 => 919540
    | 8 => 919540
    | 9 => 459770
    | _ => 0
  | 5 => match j with
    | 5 => 1034483
    | 6 => 229885
    | 7 => 459770
    | 8 => 459770
    | 9 => 229885
    | _ => 0
  | 6 => match j with
    | 6 => 1034483
    | 7 => 1839080
    | 8 => 1839080
    | 9 => 229885
    | _ => 0
  | 7 => match j with
    | 8 => 3678161
    | 9 => 1839080
    | _ => 0
  | 8 => match j with
    | 9 => 1839080
    | _ => 0
  | 9 => match j with
    | 9 => 1034483
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P4 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10041 : checkList 10 csP10041 wtP10041 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P4 C4` of degree 10. -/
def csP10042 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10042 (i j : ℕ) : ℕ :=
  match i with
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10042 : checkList 10 csP10042 wtP10042 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 C4 C4` of degree 10. -/
def csP10043 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10043 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 5000000
    | 4 => 5000000
    | 5 => 5000000
    | _ => 0
  | 3 => match j with
    | 4 => 5000000
    | 5 => 5000000
    | _ => 0
  | 4 => match j with
    | 5 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 C4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10043 : checkList 10 csP10043 wtP10043 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P8` of degree 10. -/
def csP10044 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10044 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 714286
    | 4 => 714286
    | _ => 0
  | 3 => match j with
    | 4 => 1428571
    | 5 => 714286
    | 6 => 714286
    | _ => 0
  | 4 => match j with
    | 5 => 1428571
    | 6 => 1428571
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | 7 => 1428571
    | 8 => 714286
    | _ => 0
  | 6 => match j with
    | 7 => 1428571
    | 8 => 714286
    | _ => 0
  | 7 => match j with
    | 8 => 1428571
    | 9 => 714286
    | _ => 0
  | 8 => match j with
    | 9 => 714286
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10044 : checkList 10 csP10044 wtP10044 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 P2 P3` of degree 10. -/
def csP10046 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10046 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 1250000
    | 8 => 1250000
    | _ => 0
  | 2 => match j with
    | 8 => 1250000
    | _ => 0
  | 3 => match j with
    | 4 => 1250000
    | 8 => 1250000
    | _ => 0
  | 4 => match j with
    | 8 => 1250000
    | _ => 0
  | 5 => match j with
    | 6 => 1250000
    | 8 => 1250000
    | _ => 0
  | 6 => match j with
    | 8 => 1250000
    | _ => 0
  | 7 => match j with
    | 8 => 3750000
    | 9 => 3750000
    | _ => 0
  | 8 => match j with
    | 9 => 3750000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P2 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10046 : checkList 10 csP10046 wtP10046 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 P2 C3` of degree 10. -/
def csP10047 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10047 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 6666667
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | 2 => match j with
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | 3 => match j with
    | 4 => 6666667
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | 4 => match j with
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | 5 => match j with
    | 6 => 6666667
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | 6 => match j with
    | 7 => 3333333
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P2 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10047 : checkList 10 csP10047 wtP10047 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 P5` of degree 10. -/
def csP10048 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10048 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 5 => 909091
    | 6 => 1818182
    | 7 => 1818182
    | 8 => 909091
    | _ => 0
  | 6 => match j with
    | 7 => 2727273
    | 8 => 1818182
    | 9 => 909091
    | _ => 0
  | 7 => match j with
    | 8 => 2727273
    | 9 => 1818182
    | _ => 0
  | 8 => match j with
    | 9 => 1818182
    | _ => 0
  | 9 => match j with
    | 9 => 909091
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10048 : checkList 10 csP10048 wtP10048 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 C5` of degree 10. -/
def csP10049 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10049 (i j : ℕ) : ℕ :=
  match i with
  | 5 => match j with
    | 6 => 5000000
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 7 => match j with
    | 8 => 5000000
    | 9 => 5000000
    | _ => 0
  | 8 => match j with
    | 9 => 5000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10049 : checkList 10 csP10049 wtP10049 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
