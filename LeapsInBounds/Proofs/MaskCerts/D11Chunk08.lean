module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P1 P4 P5` of degree 11. -/
def csP11064 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 4, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11064 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 1074380
    | 4 => 1074380
    | 7 => 165289
    | 9 => 165289
    | _ => 0
  | 3 => match j with
    | 4 => 1735537
    | 5 => 1074380
    | 6 => 247934
    | 7 => 495868
    | 8 => 330579
    | 9 => 495868
    | 10 => 247934
    | _ => 0
  | 4 => match j with
    | 5 => 1074380
    | 6 => 247934
    | 7 => 495868
    | 8 => 330579
    | 9 => 495868
    | 10 => 247934
    | _ => 0
  | 5 => match j with
    | 7 => 165289
    | 9 => 165289
    | _ => 0
  | 6 => match j with
    | 7 => 1404959
    | 8 => 909091
    | 9 => 413223
    | _ => 0
  | 7 => match j with
    | 8 => 1074380
    | 9 => 1074380
    | 10 => 413223
    | _ => 0
  | 8 => match j with
    | 9 => 1074380
    | 10 => 909091
    | _ => 0
  | 9 => match j with
    | 10 => 1404959
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P4 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11064 : checkList 11 csP11064 wtP11064 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P4 C5` of degree 11. -/
def csP11065 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 4, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11065 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 P4 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11065 : checkList 11 csP11065 wtP11065 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 C4 P5` of degree 11. -/
def csP11066 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 4, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11066 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 5714286
    | 4 => 2857143
    | 5 => 5714286
    | _ => 0
  | 3 => match j with
    | 4 => 5714286
    | 5 => 2857143
    | _ => 0
  | 4 => match j with
    | 5 => 5714286
    | _ => 0
  | 6 => match j with
    | 7 => 1428571
    | _ => 0
  | 9 => match j with
    | 10 => 1428571
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 C4 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11066 : checkList 11 csP11066 wtP11066 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 C4 C5` of degree 11. -/
def csP11067 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 4, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11067 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P1 P1 C4 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11067 : checkList 11 csP11067 wtP11067 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 P9` of degree 11. -/
def csP11068 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 9]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11068 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 655738
    | 4 => 655738
    | _ => 0
  | 3 => match j with
    | 4 => 1147541
    | 5 => 819672
    | 6 => 491803
    | 7 => 491803
    | 8 => 163934
    | _ => 0
  | 4 => match j with
    | 5 => 1311475
    | 6 => 983607
    | 7 => 491803
    | 8 => 327869
    | 9 => 163934
    | _ => 0
  | 5 => match j with
    | 6 => 1475410
    | 7 => 983607
    | 8 => 491803
    | 9 => 491803
    | _ => 0
  | 6 => match j with
    | 7 => 1475410
    | 8 => 983607
    | 9 => 491803
    | _ => 0
  | 7 => match j with
    | 8 => 1311475
    | 9 => 819672
    | _ => 0
  | 8 => match j with
    | 9 => 1147541
    | 10 => 655738
    | _ => 0
  | 9 => match j with
    | 10 => 655738
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P1 P9`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11068 : checkList 11 csP11068 wtP11068 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P1 C9` of degree 11. -/
def csP11069 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 9]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11069 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 5000000
    | 4 => 5000000
    | 9 => 5000000
    | 10 => 5000000
    | _ => 0
  | 3 => match j with
    | 4 => 5000000
    | 5 => 5000000
    | 10 => 5000000
    | _ => 0
  | 4 => match j with
    | 5 => 5000000
    | 6 => 5000000
    | _ => 0
  | 5 => match j with
    | 6 => 5000000
    | 7 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
    | 8 => 5000000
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

/- The reflected certificate of `P1 P1 C9`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11069 : checkList 11 csP11069 wtP11069 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 P2 P2 P2` of degree 11. -/
def csP11070 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11070 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 9090909
    | 3 => 909091
    | 4 => 909091
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | _ => 0
  | 2 => match j with
    | 3 => 909091
    | 4 => 909091
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | _ => 0
  | 3 => match j with
    | 4 => 9090909
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | _ => 0
  | 4 => match j with
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | _ => 0
  | 5 => match j with
    | 6 => 9090909
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | _ => 0
  | 6 => match j with
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | _ => 0
  | 7 => match j with
    | 8 => 9090909
    | 9 => 909091
    | 10 => 909091
    | _ => 0
  | 8 => match j with
    | 9 => 909091
    | 10 => 909091
    | _ => 0
  | 9 => match j with
    | 10 => 9090909
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P2 P2 P2`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11070 : checkList 11 csP11070 wtP11070 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 P2 P2 P2 P4` of degree 11. -/
def csP11071 : List Comp := [Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 11`. -/
def wtP11071 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 6000000
    | 3 => 4000000
    | 4 => 4000000
    | 5 => 4000000
    | 6 => 4000000
    | _ => 0
  | 2 => match j with
    | 3 => 4000000
    | 4 => 4000000
    | 5 => 4000000
    | 6 => 4000000
    | _ => 0
  | 3 => match j with
    | 4 => 6000000
    | 5 => 4000000
    | 6 => 4000000
    | _ => 0
  | 4 => match j with
    | 5 => 4000000
    | 6 => 4000000
    | _ => 0
  | 5 => match j with
    | 6 => 6000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P2 P2 P2 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP11071 : checkList 11 csP11071 wtP11071 13 (List.range (2 ^ 11)) = true := by
  have h : (2 ^ 11 : ℕ) = 256 * 8 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 8) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
