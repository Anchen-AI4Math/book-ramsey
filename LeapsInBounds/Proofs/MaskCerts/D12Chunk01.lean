module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P2 P2 P7` of degree 12. -/
def csP12114 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12114 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 6666667
    | 3 => 3333333
    | 4 => 3333333
    | _ => 0
  | 2 => match j with
    | 3 => 3333333
    | 4 => 3333333
    | _ => 0
  | 3 => match j with
    | 4 => 6666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12114 : checkList 12 csP12114 wtP12114 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 C7` of degree 12. -/
def csP12115 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12115 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 4800000
    | 5 => 1600000
    | 6 => 1600000
    | 7 => 1600000
    | 8 => 1600000
    | 9 => 1600000
    | 10 => 1600000
    | 11 => 1600000
    | _ => 0
  | 2 => match j with
    | 5 => 1600000
    | 6 => 1600000
    | 7 => 1600000
    | 8 => 1600000
    | 9 => 1600000
    | 10 => 1600000
    | 11 => 1600000
    | _ => 0
  | 3 => match j with
    | 4 => 4800000
    | 5 => 1600000
    | 6 => 1600000
    | 7 => 1600000
    | 8 => 1600000
    | 9 => 1600000
    | 10 => 1600000
    | 11 => 1600000
    | _ => 0
  | 4 => match j with
    | 5 => 1600000
    | 6 => 1600000
    | 7 => 1600000
    | 8 => 1600000
    | 9 => 1600000
    | 10 => 1600000
    | 11 => 1600000
    | _ => 0
  | 5 => match j with
    | 6 => 2800000
    | 7 => 800000
    | 10 => 800000
    | 11 => 2800000
    | _ => 0
  | 6 => match j with
    | 7 => 2800000
    | 8 => 800000
    | 11 => 800000
    | _ => 0
  | 7 => match j with
    | 8 => 2800000
    | 9 => 800000
    | _ => 0
  | 8 => match j with
    | 9 => 2800000
    | 10 => 800000
    | _ => 0
  | 9 => match j with
    | 10 => 2800000
    | 11 => 800000
    | _ => 0
  | 10 => match j with
    | 11 => 2800000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12115 : checkList 12 csP12115 wtP12115 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P3 P3 P3` of degree 12. -/
def csP12116 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 3, Comp.path 3, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12116 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 4285714
    | _ => 0
  | 4 => match j with
    | 5 => 4285714
    | 7 => 5714286
    | 10 => 5714286
    | _ => 0
  | 6 => match j with
    | 7 => 4285714
    | _ => 0
  | 7 => match j with
    | 8 => 4285714
    | 10 => 5714286
    | _ => 0
  | 9 => match j with
    | 10 => 4285714
    | _ => 0
  | 10 => match j with
    | 11 => 4285714
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P3 P3 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12116 : checkList 12 csP12116 wtP12116 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P3 P3 C3` of degree 12. -/
def csP12117 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 3, Comp.path 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12117 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 6000000
    | _ => 0
  | 4 => match j with
    | 5 => 6000000
    | 9 => 4000000
    | 10 => 4000000
    | 11 => 4000000
    | _ => 0
  | 6 => match j with
    | 7 => 6000000
    | _ => 0
  | 7 => match j with
    | 8 => 6000000
    | 9 => 4000000
    | 10 => 4000000
    | 11 => 4000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P3 P3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12117 : checkList 12 csP12117 wtP12117 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P3 C3 C3` of degree 12. -/
def csP12118 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 3, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12118 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P2 P3 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12118 : checkList 12 csP12118 wtP12118 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P3 P6` of degree 12. -/
def csP12119 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 3, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12119 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 2500000
    | 6 => 178571
    | 7 => 892857
    | 8 => 357143
    | 9 => 357143
    | 10 => 892857
    | 11 => 178571
    | _ => 0
  | 2 => match j with
    | 6 => 178571
    | 7 => 892857
    | 8 => 357143
    | 9 => 357143
    | 10 => 892857
    | 11 => 178571
    | _ => 0
  | 3 => match j with
    | 4 => 1071429
    | _ => 0
  | 4 => match j with
    | 5 => 1071429
    | 7 => 1428571
    | 10 => 1428571
    | _ => 0
  | 6 => match j with
    | 7 => 1071429
    | 8 => 714286
    | 9 => 535714
    | _ => 0
  | 7 => match j with
    | 8 => 1250000
    | _ => 0
  | 8 => match j with
    | 11 => 535714
    | _ => 0
  | 9 => match j with
    | 10 => 1250000
    | 11 => 714286
    | _ => 0
  | 10 => match j with
    | 11 => 1071429
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P3 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12119 : checkList 12 csP12119 wtP12119 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P3 C6` of degree 12. -/
def csP12120 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 3, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12120 (i j : ℕ) : ℕ :=
  match i with
  | 6 => match j with
    | 7 => 4545455
    | 8 => 3636364
    | 9 => 1818182
    | 10 => 3636364
    | 11 => 4545455
    | _ => 0
  | 7 => match j with
    | 8 => 4545455
    | 9 => 3636364
    | 10 => 1818182
    | 11 => 3636364
    | _ => 0
  | 8 => match j with
    | 9 => 4545455
    | 10 => 3636364
    | 11 => 1818182
    | _ => 0
  | 9 => match j with
    | 10 => 4545455
    | 11 => 3636364
    | _ => 0
  | 10 => match j with
    | 11 => 4545455
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P3 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12120 : checkList 12 csP12120 wtP12120 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 C3 C3 C3` of degree 12. -/
def csP12121 : List Comp := [Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12121 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P2 C3 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12121 : checkList 12 csP12121 wtP12121 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
