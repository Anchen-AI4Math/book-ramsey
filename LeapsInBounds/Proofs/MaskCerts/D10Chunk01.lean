module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P1 P1 P1 C3 C3` of degree 10. -/
def csP10016 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10016 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
  | 5 => match j with
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
  | 6 => match j with
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P1 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10016 : checkList 10 csP10016 wtP10016 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 P6` of degree 10. -/
def csP10017 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10017 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P1 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10017 : checkList 10 csP10017 wtP10017 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P1 C6` of degree 10. -/
def csP10018 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10018 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P1 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10018 : checkList 10 csP10018 wtP10018 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P2 P2 P3` of degree 10. -/
def csP10019 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10019 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 1666667
    | 8 => 1666667
    | _ => 0
  | 4 => match j with
    | 8 => 1666667
    | _ => 0
  | 5 => match j with
    | 6 => 1666667
    | 8 => 1666667
    | _ => 0
  | 6 => match j with
    | 8 => 1666667
    | _ => 0
  | 7 => match j with
    | 8 => 3333333
    | 9 => 3333333
    | _ => 0
  | 8 => match j with
    | 9 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P2 P2 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10019 : checkList 10 csP10019 wtP10019 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P2 P2 C3` of degree 10. -/
def csP10020 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10020 (i j : ℕ) : ℕ :=
  match i with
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

/- The reflected certificate of `P1 P1 P1 P2 P2 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10020 : checkList 10 csP10020 wtP10020 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P2 P5` of degree 10. -/
def csP10021 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10021 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P2 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10021 : checkList 10 csP10021 wtP10021 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P2 C5` of degree 10. -/
def csP10022 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10022 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P2 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10022 : checkList 10 csP10022 wtP10022 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P3 P4` of degree 10. -/
def csP10023 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10023 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 4 => match j with
    | 5 => 2000000
    | 6 => 500000
    | 7 => 1000000
    | 8 => 1000000
    | 9 => 500000
    | _ => 0
  | 6 => match j with
    | 6 => 500000
    | 7 => 1000000
    | 8 => 1000000
    | _ => 0
  | 7 => match j with
    | 8 => 2000000
    | 9 => 1000000
    | _ => 0
  | 8 => match j with
    | 9 => 1000000
    | _ => 0
  | 9 => match j with
    | 9 => 500000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10023 : checkList 10 csP10023 wtP10023 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P3 C4` of degree 10. -/
def csP10024 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10024 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 P3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10024 : checkList 10 csP10024 wtP10024 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 C3 P4` of degree 10. -/
def csP10025 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10025 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 6666667
    | 3 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 1 => match j with
    | 1 => 6666667
    | 3 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | 2 => match j with
    | 2 => 6666667
    | 3 => 3333333
    | 4 => 3333333
    | 5 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 C3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10025 : checkList 10 csP10025 wtP10025 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 C3 C4` of degree 10. -/
def csP10026 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10026 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P1 C3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10026 : checkList 10 csP10026 wtP10026 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P1 P7` of degree 10. -/
def csP10027 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10027 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 4 => 1250000
    | 5 => 1250000
    | _ => 0
  | 4 => match j with
    | 5 => 1875000
    | 6 => 1250000
    | 7 => 625000
    | 8 => 625000
    | _ => 0
  | 5 => match j with
    | 6 => 1875000
    | 7 => 1250000
    | 8 => 625000
    | _ => 0
  | 6 => match j with
    | 7 => 1875000
    | 8 => 1250000
    | _ => 0
  | 7 => match j with
    | 8 => 1875000
    | 9 => 1250000
    | _ => 0
  | 8 => match j with
    | 9 => 1250000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P1 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10027 : checkList 10 csP10027 wtP10027 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 P2 P2 P2` of degree 10. -/
def csP10029 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10029 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 3636364
    | 1 => 909091
    | 2 => 909091
    | 3 => 909091
    | 4 => 909091
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | _ => 0
  | 1 => match j with
    | 1 => 3636364
    | 2 => 909091
    | 3 => 909091
    | 4 => 909091
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | _ => 0
  | 2 => match j with
    | 3 => 3636364
    | 4 => 909091
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | _ => 0
  | 3 => match j with
    | 4 => 909091
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | _ => 0
  | 4 => match j with
    | 5 => 3636364
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | _ => 0
  | 5 => match j with
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | _ => 0
  | 6 => match j with
    | 7 => 3636364
    | 8 => 909091
    | 9 => 909091
    | _ => 0
  | 7 => match j with
    | 8 => 909091
    | 9 => 909091
    | _ => 0
  | 8 => match j with
    | 9 => 3636364
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 P2 P2 P2`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10029 : checkList 10 csP10029 wtP10029 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 P2 P4` of degree 10. -/
def csP10030 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10030 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 2857143
    | 1 => 1428571
    | 2 => 1428571
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | 1 => match j with
    | 1 => 2857143
    | 2 => 1428571
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | 2 => match j with
    | 3 => 2857143
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 P2 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10030 : checkList 10 csP10030 wtP10030 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 P2 C4` of degree 10. -/
def csP10031 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10031 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P2 P2 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10031 : checkList 10 csP10031 wtP10031 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P2 P3 P3` of degree 10. -/
def csP10032 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10032 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 983607
    | 1 => 655738
    | 2 => 163934
    | 3 => 163934
    | 5 => 491803
    | 8 => 491803
    | _ => 0
  | 1 => match j with
    | 1 => 983607
    | 2 => 163934
    | 3 => 163934
    | 5 => 491803
    | 8 => 491803
    | _ => 0
  | 2 => match j with
    | 3 => 327869
    | 5 => 163934
    | 8 => 163934
    | _ => 0
  | 3 => match j with
    | 5 => 163934
    | 8 => 163934
    | _ => 0
  | 4 => match j with
    | 4 => 327869
    | 5 => 2377049
    | 6 => 2295082
    | 8 => 409836
    | _ => 0
  | 5 => match j with
    | 6 => 2377049
    | 7 => 409836
    | 8 => 1803279
    | 9 => 409836
    | _ => 0
  | 6 => match j with
    | 6 => 327869
    | 8 => 409836
    | _ => 0
  | 7 => match j with
    | 7 => 327869
    | 8 => 2377049
    | 9 => 2295082
    | _ => 0
  | 8 => match j with
    | 9 => 2377049
    | _ => 0
  | 9 => match j with
    | 9 => 327869
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P2 P3 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10032 : checkList 10 csP10032 wtP10032 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
