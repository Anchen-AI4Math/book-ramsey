module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P2 P3 P4` of degree 10. -/
def csP10050 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10050 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 2500000
    | 4 => 2500000
    | _ => 0
  | 2 => match j with
    | 4 => 2500000
    | _ => 0
  | 3 => match j with
    | 4 => 2500000
    | 5 => 2500000
    | _ => 0
  | 4 => match j with
    | 5 => 2500000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10050 : checkList 10 csP10050 wtP10050 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P3 C4` of degree 10. -/
def csP10051 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10051 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P2 P3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10051 : checkList 10 csP10051 wtP10051 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 C3 P4` of degree 10. -/
def csP10052 : List Comp := [Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10052 (i j : ℕ) : ℕ :=
  match i with
  | 3 => match j with
    | 7 => 1111111
    | 8 => 1111111
    | _ => 0
  | 4 => match j with
    | 7 => 1111111
    | 8 => 1111111
    | _ => 0
  | 5 => match j with
    | 7 => 1111111
    | 8 => 1111111
    | _ => 0
  | 6 => match j with
    | 7 => 2222222
    | 8 => 2222222
    | _ => 0
  | 7 => match j with
    | 8 => 4444444
    | 9 => 2222222
    | _ => 0
  | 8 => match j with
    | 9 => 2222222
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 C3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10052 : checkList 10 csP10052 wtP10052 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 C3 C4` of degree 10. -/
def csP10053 : List Comp := [Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10053 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P2 C3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10053 : checkList 10 csP10053 wtP10053 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P7` of degree 10. -/
def csP10054 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10054 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P2 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10054 : checkList 10 csP10054 wtP10054 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 P3 P3` of degree 10. -/
def csP10056 : List Comp := [Comp.path 1, Comp.path 3, Comp.path 3, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10056 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 2 => 162602
    | 5 => 162602
    | 8 => 162602
    | _ => 0
  | 1 => match j with
    | 1 => 406504
    | 2 => 3577236
    | 3 => 3170732
    | 5 => 569106
    | 8 => 569106
    | _ => 0
  | 2 => match j with
    | 3 => 3577236
    | 4 => 569106
    | 5 => 2113821
    | 6 => 569106
    | 7 => 569106
    | 8 => 2113821
    | 9 => 569106
    | _ => 0
  | 3 => match j with
    | 3 => 406504
    | 5 => 569106
    | 8 => 569106
    | _ => 0
  | 4 => match j with
    | 4 => 406504
    | 5 => 3577236
    | 6 => 3170732
    | 8 => 569106
    | _ => 0
  | 5 => match j with
    | 6 => 3577236
    | 7 => 569106
    | 8 => 2113821
    | 9 => 569106
    | _ => 0
  | 6 => match j with
    | 6 => 406504
    | 8 => 569106
    | _ => 0
  | 7 => match j with
    | 7 => 406504
    | 8 => 3577236
    | 9 => 3170732
    | _ => 0
  | 8 => match j with
    | 9 => 3577236
    | _ => 0
  | 9 => match j with
    | 9 => 406504
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 P3 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10056 : checkList 10 csP10056 wtP10056 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 P3 C3` of degree 10. -/
def csP10057 : List Comp := [Comp.path 1, Comp.path 3, Comp.path 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10057 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 4000000
    | 3 => 4000000
    | _ => 0
  | 2 => match j with
    | 3 => 4000000
    | 7 => 2000000
    | 8 => 2000000
    | 9 => 2000000
    | _ => 0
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

/- The reflected certificate of `P1 P3 P3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10057 : checkList 10 csP10057 wtP10057 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 C3 C3` of degree 10. -/
def csP10058 : List Comp := [Comp.path 1, Comp.path 3, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10058 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 7142857
    | _ => 0
  | 2 => match j with
    | 3 => 7142857
    | _ => 0
  | 4 => match j with
    | 7 => 2857143
    | 8 => 2857143
    | 9 => 2857143
    | _ => 0
  | 5 => match j with
    | 7 => 2857143
    | 8 => 2857143
    | 9 => 2857143
    | _ => 0
  | 6 => match j with
    | 7 => 2857143
    | 8 => 2857143
    | 9 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P3 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10058 : checkList 10 csP10058 wtP10058 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 P6` of degree 10. -/
def csP10059 : List Comp := [Comp.path 1, Comp.path 3, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10059 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P3 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10059 : checkList 10 csP10059 wtP10059 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P3 C6` of degree 10. -/
def csP10060 : List Comp := [Comp.path 1, Comp.path 3, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10060 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P3 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10060 : checkList 10 csP10060 wtP10060 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C3 C3 C3` of degree 10. -/
def csP10061 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10061 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 4 => 10000000
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
  | 2 => match j with
    | 4 => 10000000
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
  | 3 => match j with
    | 4 => 10000000
    | 5 => 10000000
    | 6 => 10000000
    | 7 => 10000000
    | 8 => 10000000
    | 9 => 10000000
    | _ => 0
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

/- The reflected certificate of `P1 C3 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10061 : checkList 10 csP10061 wtP10061 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C3 P6` of degree 10. -/
def csP10062 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10062 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 5 => 1428571
    | 8 => 1428571
    | _ => 0
  | 2 => match j with
    | 5 => 1428571
    | 8 => 1428571
    | _ => 0
  | 3 => match j with
    | 5 => 1428571
    | 8 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 2857143
    | 6 => 2857143
    | _ => 0
  | 5 => match j with
    | 6 => 2857143
    | _ => 0
  | 7 => match j with
    | 8 => 2857143
    | 9 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C3 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10062 : checkList 10 csP10062 wtP10062 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C3 C6` of degree 10. -/
def csP10063 : List Comp := [Comp.path 1, Comp.cycle 3, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10063 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | _ => 0
  | 2 => match j with
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 5714286
    | 6 => 2857143
    | 8 => 2857143
    | 9 => 5714286
    | _ => 0
  | 5 => match j with
    | 6 => 5714286
    | 7 => 2857143
    | 9 => 2857143
    | _ => 0
  | 6 => match j with
    | 7 => 5714286
    | 8 => 2857143
    | _ => 0
  | 7 => match j with
    | 8 => 5714286
    | 9 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 5714286
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C3 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10063 : checkList 10 csP10063 wtP10063 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P4 P5` of degree 10. -/
def csP10064 : List Comp := [Comp.path 1, Comp.path 4, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10064 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P4 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10064 : checkList 10 csP10064 wtP10064 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P4 C5` of degree 10. -/
def csP10065 : List Comp := [Comp.path 1, Comp.path 4, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10065 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P4 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10065 : checkList 10 csP10065 wtP10065 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C4 P5` of degree 10. -/
def csP10066 : List Comp := [Comp.path 1, Comp.cycle 4, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10066 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 C4 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10066 : checkList 10 csP10066 wtP10066 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
