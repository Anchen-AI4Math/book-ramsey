module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P3 P3 P4` of degree 10. -/
def csP10087 : List Comp := [Comp.path 3, Comp.path 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10087 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 0 => 147059
    | 1 => 1617647
    | 2 => 1764706
    | 4 => 147059
    | _ => 0
  | 1 => match j with
    | 2 => 1617647
    | 3 => 147059
    | 4 => 588235
    | 5 => 147059
    | 6 => 441176
    | 7 => 588235
    | 8 => 588235
    | 9 => 441176
    | _ => 0
  | 2 => match j with
    | 2 => 147059
    | 4 => 147059
    | _ => 0
  | 3 => match j with
    | 3 => 147059
    | 4 => 1617647
    | 5 => 1764706
    | _ => 0
  | 4 => match j with
    | 5 => 1617647
    | 6 => 441176
    | 7 => 588235
    | 8 => 588235
    | 9 => 441176
    | _ => 0
  | 5 => match j with
    | 5 => 147059
    | _ => 0
  | 6 => match j with
    | 6 => 735294
    | 7 => 882353
    | 8 => 1029412
    | 9 => 441176
    | _ => 0
  | 7 => match j with
    | 8 => 1617647
    | 9 => 1029412
    | _ => 0
  | 8 => match j with
    | 9 => 882353
    | _ => 0
  | 9 => match j with
    | 9 => 735294
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10087 : checkList 10 csP10087 wtP10087 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P3 C4` of degree 10. -/
def csP10088 : List Comp := [Comp.path 3, Comp.path 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10088 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P3 P3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10088 : checkList 10 csP10088 wtP10088 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 C3 P4` of degree 10. -/
def csP10089 : List Comp := [Comp.path 3, Comp.cycle 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10089 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 4000000
    | 2 => 4000000
    | _ => 0
  | 1 => match j with
    | 2 => 4000000
    | 3 => 2000000
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 C3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10089 : checkList 10 csP10089 wtP10089 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 C3 C4` of degree 10. -/
def csP10090 : List Comp := [Comp.path 3, Comp.cycle 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10090 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P3 C3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10090 : checkList 10 csP10090 wtP10090 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 P7` of degree 10. -/
def csP10091 : List Comp := [Comp.path 3, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10091 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 1153846
    | 2 => 1153846
    | _ => 0
  | 1 => match j with
    | 2 => 1153846
    | 4 => 384615
    | 5 => 384615
    | 6 => 384615
    | 7 => 384615
    | 8 => 384615
    | _ => 0
  | 3 => match j with
    | 4 => 769231
    | 5 => 769231
    | _ => 0
  | 4 => match j with
    | 5 => 1538462
    | 6 => 769231
    | 7 => 384615
    | 8 => 384615
    | _ => 0
  | 5 => match j with
    | 6 => 1153846
    | 7 => 769231
    | 8 => 384615
    | _ => 0
  | 6 => match j with
    | 7 => 1153846
    | 8 => 769231
    | _ => 0
  | 7 => match j with
    | 8 => 1538462
    | 9 => 769231
    | _ => 0
  | 8 => match j with
    | 9 => 769231
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10091 : checkList 10 csP10091 wtP10091 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P3 C7` of degree 10. -/
def csP10092 : List Comp := [Comp.path 3, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10092 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 3333333
    | 2 => 3333333
    | _ => 0
  | 1 => match j with
    | 2 => 3333333
    | 3 => 833333
    | 4 => 833333
    | 5 => 833333
    | 6 => 833333
    | 7 => 833333
    | 8 => 833333
    | 9 => 833333
    | _ => 0
  | 3 => match j with
    | 4 => 1666667
    | 5 => 833333
    | 8 => 833333
    | 9 => 1666667
    | _ => 0
  | 4 => match j with
    | 5 => 1666667
    | 6 => 833333
    | 9 => 833333
    | _ => 0
  | 5 => match j with
    | 6 => 1666667
    | 7 => 833333
    | _ => 0
  | 6 => match j with
    | 7 => 1666667
    | 8 => 833333
    | _ => 0
  | 7 => match j with
    | 8 => 1666667
    | 9 => 833333
    | _ => 0
  | 8 => match j with
    | 9 => 1666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P3 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10092 : checkList 10 csP10092 wtP10092 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 C3 P4` of degree 10. -/
def csP10093 : List Comp := [Comp.cycle 3, Comp.cycle 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10093 (i j : ℕ) : ℕ :=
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
  | 8 => match j with
    | 9 => 7142857
    | _ => 0
  | _ => 0

/- The reflected certificate of `C3 C3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10093 : checkList 10 csP10093 wtP10093 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 C3 C4` of degree 10. -/
def csP10094 : List Comp := [Comp.cycle 3, Comp.cycle 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10094 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 4444444
    | 4 => 4444444
    | 5 => 4444444
    | _ => 0
  | 1 => match j with
    | 3 => 4444444
    | 4 => 4444444
    | 5 => 4444444
    | _ => 0
  | 2 => match j with
    | 3 => 4444444
    | 4 => 4444444
    | 5 => 4444444
    | _ => 0
  | 6 => match j with
    | 7 => 5555556
    | 9 => 5555556
    | _ => 0
  | 7 => match j with
    | 8 => 5555556
    | _ => 0
  | 8 => match j with
    | 9 => 5555556
    | _ => 0
  | _ => 0

/- The reflected certificate of `C3 C3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10094 : checkList 10 csP10094 wtP10094 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 P7` of degree 10. -/
def csP10095 : List Comp := [Comp.cycle 3, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10095 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 4 => 1428571
    | 8 => 1428571
    | _ => 0
  | 1 => match j with
    | 4 => 1428571
    | 8 => 1428571
    | _ => 0
  | 2 => match j with
    | 4 => 1428571
    | 8 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 2857143
    | 5 => 2857143
    | _ => 0
  | 4 => match j with
    | 5 => 2857143
    | _ => 0
  | 7 => match j with
    | 8 => 2857143
    | 9 => 2857143
    | _ => 0
  | 8 => match j with
    | 9 => 2857143
    | _ => 0
  | _ => 0

/- The reflected certificate of `C3 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10095 : checkList 10 csP10095 wtP10095 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 C7` of degree 10. -/
def csP10096 : List Comp := [Comp.cycle 3, Comp.cycle 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10096 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | _ => 0
  | 1 => match j with
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | _ => 0
  | 2 => match j with
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | 7 => 1428571
    | 8 => 1428571
    | 9 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 5714286
    | 5 => 2857143
    | 8 => 2857143
    | 9 => 5714286
    | _ => 0
  | 4 => match j with
    | 5 => 5714286
    | 6 => 2857143
    | 9 => 2857143
    | _ => 0
  | 5 => match j with
    | 6 => 5714286
    | 7 => 2857143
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

/- The reflected certificate of `C3 C7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10096 : checkList 10 csP10096 wtP10096 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P4 P6` of degree 10. -/
def csP10097 : List Comp := [Comp.path 4, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10097 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P4 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10097 : checkList 10 csP10097 wtP10097 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P4 C6` of degree 10. -/
def csP10098 : List Comp := [Comp.path 4, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10098 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P4 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10098 : checkList 10 csP10098 wtP10098 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C4 P6` of degree 10. -/
def csP10099 : List Comp := [Comp.cycle 4, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10099 (i j : ℕ) : ℕ :=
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
  | _ => 0

/- The reflected certificate of `C4 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10099 : checkList 10 csP10099 wtP10099 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C4 C6` of degree 10. -/
def csP10100 : List Comp := [Comp.cycle 4, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10100 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 4000000
    | 2 => 4000000
    | 3 => 4000000
    | _ => 0
  | 1 => match j with
    | 2 => 4000000
    | 3 => 4000000
    | _ => 0
  | 2 => match j with
    | 3 => 4000000
    | _ => 0
  | 4 => match j with
    | 5 => 2000000
    | 9 => 2000000
    | _ => 0
  | 5 => match j with
    | 6 => 2000000
    | _ => 0
  | 6 => match j with
    | 7 => 2000000
    | _ => 0
  | 7 => match j with
    | 8 => 2000000
    | _ => 0
  | 8 => match j with
    | 9 => 2000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `C4 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10100 : checkList 10 csP10100 wtP10100 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P5 P5` of degree 10. -/
def csP10101 : List Comp := [Comp.path 5, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10101 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 2500000
    | 2 => 2500000
    | _ => 0
  | 1 => match j with
    | 2 => 2500000
    | 3 => 1250000
    | 6 => 1250000
    | 8 => 1250000
    | _ => 0
  | 2 => match j with
    | 3 => 2500000
    | 4 => 2500000
    | _ => 0
  | 3 => match j with
    | 4 => 2500000
    | 6 => 1250000
    | 8 => 1250000
    | _ => 0
  | 5 => match j with
    | 6 => 2500000
    | 7 => 2500000
    | _ => 0
  | 6 => match j with
    | 7 => 2500000
    | 8 => 1250000
    | _ => 0
  | 7 => match j with
    | 8 => 2500000
    | 9 => 2500000
    | _ => 0
  | 8 => match j with
    | 9 => 2500000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P5 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10101 : checkList 10 csP10101 wtP10101 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P5 C5` of degree 10. -/
def csP10102 : List Comp := [Comp.path 5, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 10`. -/
def wtP10102 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P5 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP10102 : checkList 10 csP10102 wtP10102 14 (List.range (2 ^ 10)) = true := by
  have h : (2 ^ 10 : ℕ) = 256 * 4 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 4) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
