module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P2 P2 C4 C4` of degree 12. -/
def csP12170 : List Comp := [Comp.path 2, Comp.path 2, Comp.cycle 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12170 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P2 P2 C4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12170 : checkList 12 csP12170 wtP12170 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P8` of degree 12. -/
def csP12171 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12171 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 2702703
    | 2 => 2702703
    | 3 => 2702703
    | 4 => 810811
    | 5 => 540541
    | 10 => 540541
    | 11 => 810811
    | _ => 0
  | 1 => match j with
    | 2 => 2702703
    | 3 => 2702703
    | 4 => 810811
    | 5 => 540541
    | 10 => 540541
    | 11 => 810811
    | _ => 0
  | 2 => match j with
    | 3 => 2702703
    | 4 => 810811
    | 5 => 540541
    | 10 => 540541
    | 11 => 810811
    | _ => 0
  | 3 => match j with
    | 4 => 810811
    | 5 => 540541
    | 10 => 540541
    | 11 => 810811
    | _ => 0
  | 4 => match j with
    | 5 => 1621622
    | _ => 0
  | 5 => match j with
    | 7 => 540541
    | 10 => 1081081
    | _ => 0
  | 8 => match j with
    | 10 => 540541
    | _ => 0
  | 10 => match j with
    | 11 => 1621622
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12171 : checkList 12 csP12171 wtP12171 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 C8` of degree 12. -/
def csP12172 : List Comp := [Comp.path 2, Comp.path 2, Comp.cycle 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12172 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 6913580
    | 2 => 2037037
    | 3 => 2037037
    | 4 => 432099
    | 5 => 432099
    | 6 => 432099
    | 7 => 432099
    | 8 => 432099
    | 9 => 432099
    | 10 => 432099
    | 11 => 432099
    | _ => 0
  | 1 => match j with
    | 2 => 2037037
    | 3 => 2037037
    | 4 => 432099
    | 5 => 432099
    | 6 => 432099
    | 7 => 432099
    | 8 => 432099
    | 9 => 432099
    | 10 => 432099
    | 11 => 432099
    | _ => 0
  | 2 => match j with
    | 3 => 6913580
    | 4 => 432099
    | 5 => 432099
    | 6 => 432099
    | 7 => 432099
    | 8 => 432099
    | 9 => 432099
    | 10 => 432099
    | 11 => 432099
    | _ => 0
  | 3 => match j with
    | 4 => 432099
    | 5 => 432099
    | 6 => 432099
    | 7 => 432099
    | 8 => 432099
    | 9 => 432099
    | 10 => 432099
    | 11 => 432099
    | _ => 0
  | 4 => match j with
    | 5 => 493827
    | 7 => 123457
    | 8 => 123457
    | 9 => 123457
    | 11 => 493827
    | _ => 0
  | 5 => match j with
    | 6 => 493827
    | 8 => 123457
    | 9 => 123457
    | 10 => 123457
    | _ => 0
  | 6 => match j with
    | 7 => 493827
    | 9 => 123457
    | 10 => 123457
    | 11 => 123457
    | _ => 0
  | 7 => match j with
    | 8 => 493827
    | 10 => 123457
    | 11 => 123457
    | _ => 0
  | 8 => match j with
    | 9 => 493827
    | 11 => 123457
    | _ => 0
  | 9 => match j with
    | 10 => 493827
    | _ => 0
  | 10 => match j with
    | 11 => 493827
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 C8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12172 : checkList 12 csP12172 wtP12172 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P3 P3 P4` of degree 12. -/
def csP12173 : List Comp := [Comp.path 2, Comp.path 3, Comp.path 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12173 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 3076923
    | 2 => 769231
    | 3 => 1538462
    | 4 => 769231
    | 5 => 769231
    | 6 => 1538462
    | 7 => 769231
    | _ => 0
  | 1 => match j with
    | 2 => 769231
    | 3 => 1538462
    | 4 => 769231
    | 5 => 769231
    | 6 => 1538462
    | 7 => 769231
    | _ => 0
  | 2 => match j with
    | 3 => 1538462
    | _ => 0
  | 3 => match j with
    | 4 => 1538462
    | 6 => 3076923
    | _ => 0
  | 5 => match j with
    | 6 => 1538462
    | _ => 0
  | 6 => match j with
    | 7 => 1538462
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P3 P3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12173 : checkList 12 csP12173 wtP12173 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P3 P3 C4` of degree 12. -/
def csP12174 : List Comp := [Comp.path 2, Comp.path 3, Comp.path 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12174 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 2 => 1250000
    | 4 => 1250000
    | 5 => 1250000
    | 7 => 1250000
    | _ => 0
  | 1 => match j with
    | 2 => 1250000
    | 4 => 1250000
    | 5 => 1250000
    | 7 => 1250000
    | _ => 0
  | 2 => match j with
    | 3 => 2500000
    | _ => 0
  | 3 => match j with
    | 4 => 2500000
    | 8 => 1250000
    | 9 => 1250000
    | 10 => 1250000
    | 11 => 1250000
    | _ => 0
  | 5 => match j with
    | 6 => 2500000
    | _ => 0
  | 6 => match j with
    | 7 => 2500000
    | 8 => 1250000
    | 9 => 1250000
    | 10 => 1250000
    | 11 => 1250000
    | _ => 0
  | 8 => match j with
    | 9 => 3333333
    | 10 => 1666667
    | 11 => 3333333
    | _ => 0
  | 9 => match j with
    | 10 => 3333333
    | 11 => 1666667
    | _ => 0
  | 10 => match j with
    | 11 => 3333333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P3 P3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12174 : checkList 12 csP12174 wtP12174 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P3 C3 P4` of degree 12. -/
def csP12175 : List Comp := [Comp.path 2, Comp.path 3, Comp.cycle 3, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12175 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | _ => 0
  | 1 => match j with
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | _ => 0
  | 2 => match j with
    | 3 => 5454545
    | _ => 0
  | 3 => match j with
    | 4 => 5454545
    | 5 => 3636364
    | 6 => 3636364
    | 7 => 3636364
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P3 C3 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12175 : checkList 12 csP12175 wtP12175 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P3 C3 C4` of degree 12. -/
def csP12176 : List Comp := [Comp.path 2, Comp.path 3, Comp.cycle 3, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12176 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 3200000
    | 5 => 800000
    | 6 => 800000
    | 7 => 800000
    | _ => 0
  | 1 => match j with
    | 5 => 800000
    | 6 => 800000
    | 7 => 800000
    | _ => 0
  | 2 => match j with
    | 5 => 533333
    | 6 => 533333
    | 7 => 533333
    | _ => 0
  | 4 => match j with
    | 5 => 533333
    | 6 => 533333
    | 7 => 533333
    | _ => 0
  | 5 => match j with
    | 8 => 2800000
    | 9 => 2800000
    | 10 => 2800000
    | 11 => 2800000
    | _ => 0
  | 6 => match j with
    | 8 => 2800000
    | 9 => 2800000
    | 10 => 2800000
    | 11 => 2800000
    | _ => 0
  | 7 => match j with
    | 8 => 2800000
    | 9 => 2800000
    | 10 => 2800000
    | 11 => 2800000
    | _ => 0
  | 8 => match j with
    | 9 => 2666667
    | 11 => 2666667
    | _ => 0
  | 9 => match j with
    | 10 => 2666667
    | _ => 0
  | 10 => match j with
    | 11 => 2666667
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P3 C3 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12176 : checkList 12 csP12176 wtP12176 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P3 P7` of degree 12. -/
def csP12177 : List Comp := [Comp.path 2, Comp.path 3, Comp.path 7]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12177 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 5000000
    | 5 => 1250000
    | 6 => 1250000
    | 10 => 1250000
    | 11 => 1250000
    | _ => 0
  | 1 => match j with
    | 5 => 1250000
    | 6 => 1250000
    | 10 => 1250000
    | 11 => 1250000
    | _ => 0
  | 5 => match j with
    | 6 => 2500000
    | _ => 0
  | 10 => match j with
    | 11 => 2500000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P3 P7`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12177 : checkList 12 csP12177 wtP12177 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
