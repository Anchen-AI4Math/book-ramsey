module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P1 P11` of degree 12. -/
def csP12154 : List Comp := [Comp.path 1, Comp.path 11]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12154 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 2 => 242070
    | 10 => 242070
    | _ => 0
  | 1 => match j with
    | 2 => 484140
    | 3 => 342237
    | 4 => 191987
    | 5 => 141903
    | 7 => 141903
    | 8 => 191987
    | _ => 0
  | 2 => match j with
    | 8 => 383973
    | 9 => 100167
    | _ => 0
  | 3 => match j with
    | 4 => 1227045
    | 5 => 984975
    | 6 => 141903
    | 10 => 100167
    | _ => 0
  | 4 => match j with
    | 5 => 1527546
    | 6 => 1310518
    | 7 => 375626
    | 8 => 150250
    | 10 => 383973
    | 11 => 191987
    | _ => 0
  | 5 => match j with
    | 6 => 1310518
    | 7 => 1085142
    | 8 => 375626
    | 11 => 141903
    | _ => 0
  | 6 => match j with
    | 7 => 1310518
    | 8 => 1310518
    | 9 => 141903
    | _ => 0
  | 7 => match j with
    | 8 => 1527546
    | 9 => 984975
    | 11 => 141903
    | _ => 0
  | 8 => match j with
    | 9 => 1227045
    | 11 => 191987
    | _ => 0
  | 9 => match j with
    | 11 => 342237
    | _ => 0
  | 10 => match j with
    | 11 => 484140
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 P11`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12154 : checkList 12 csP12154 wtP12154 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P1 C11` of degree 12. -/
def csP12155 : List Comp := [Comp.path 1, Comp.cycle 11]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12155 (i j : ℕ) : ℕ :=
  match i with
  | 1 => match j with
    | 2 => 5833333
    | 3 => 3333333
    | 4 => 833333
    | 5 => 833333
    | 6 => 833333
    | 7 => 833333
    | 8 => 833333
    | 9 => 833333
    | 10 => 3333333
    | 11 => 5833333
    | _ => 0
  | 2 => match j with
    | 3 => 5833333
    | 4 => 3333333
    | 5 => 833333
    | 6 => 833333
    | 7 => 833333
    | 8 => 833333
    | 9 => 833333
    | 10 => 833333
    | 11 => 3333333
    | _ => 0
  | 3 => match j with
    | 4 => 5833333
    | 5 => 3333333
    | 6 => 833333
    | 7 => 833333
    | 8 => 833333
    | 9 => 833333
    | 10 => 833333
    | 11 => 833333
    | _ => 0
  | 4 => match j with
    | 5 => 5833333
    | 6 => 3333333
    | 7 => 833333
    | 8 => 833333
    | 9 => 833333
    | 10 => 833333
    | 11 => 833333
    | _ => 0
  | 5 => match j with
    | 6 => 5833333
    | 7 => 3333333
    | 8 => 833333
    | 9 => 833333
    | 10 => 833333
    | 11 => 833333
    | _ => 0
  | 6 => match j with
    | 7 => 5833333
    | 8 => 3333333
    | 9 => 833333
    | 10 => 833333
    | 11 => 833333
    | _ => 0
  | 7 => match j with
    | 8 => 5833333
    | 9 => 3333333
    | 10 => 833333
    | 11 => 833333
    | _ => 0
  | 8 => match j with
    | 9 => 5833333
    | 10 => 3333333
    | 11 => 833333
    | _ => 0
  | 9 => match j with
    | 10 => 5833333
    | 11 => 3333333
    | _ => 0
  | 10 => match j with
    | 11 => 5833333
    | _ => 0
  | _ => 0

/- The reflected certificate of `P1 C11`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12155 : checkList 12 csP12155 wtP12155 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P2 P2 P2 P2` of degree 12. -/
def csP12156 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12156 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 9090909
    | 2 => 909091
    | 3 => 909091
    | 4 => 909091
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | 11 => 909091
    | _ => 0
  | 1 => match j with
    | 2 => 909091
    | 3 => 909091
    | 4 => 909091
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | 11 => 909091
    | _ => 0
  | 2 => match j with
    | 3 => 9090909
    | 4 => 909091
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | 11 => 909091
    | _ => 0
  | 3 => match j with
    | 4 => 909091
    | 5 => 909091
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | 11 => 909091
    | _ => 0
  | 4 => match j with
    | 5 => 9090909
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | 11 => 909091
    | _ => 0
  | 5 => match j with
    | 6 => 909091
    | 7 => 909091
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | 11 => 909091
    | _ => 0
  | 6 => match j with
    | 7 => 9090909
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | 11 => 909091
    | _ => 0
  | 7 => match j with
    | 8 => 909091
    | 9 => 909091
    | 10 => 909091
    | 11 => 909091
    | _ => 0
  | 8 => match j with
    | 9 => 9090909
    | 10 => 909091
    | 11 => 909091
    | _ => 0
  | 9 => match j with
    | 10 => 909091
    | 11 => 909091
    | _ => 0
  | 10 => match j with
    | 11 => 9090909
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P2 P2 P2 P2`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12156 : checkList 12 csP12156 wtP12156 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P2 P2 P4` of degree 12. -/
def csP12157 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12157 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 8888889
    | 2 => 1111111
    | 3 => 1111111
    | 4 => 1111111
    | 5 => 1111111
    | 6 => 1111111
    | 7 => 1111111
    | _ => 0
  | 1 => match j with
    | 2 => 1111111
    | 3 => 1111111
    | 4 => 1111111
    | 5 => 1111111
    | 6 => 1111111
    | 7 => 1111111
    | _ => 0
  | 2 => match j with
    | 3 => 8888889
    | 4 => 1111111
    | 5 => 1111111
    | 6 => 1111111
    | 7 => 1111111
    | _ => 0
  | 3 => match j with
    | 4 => 1111111
    | 5 => 1111111
    | 6 => 1111111
    | 7 => 1111111
    | _ => 0
  | 4 => match j with
    | 5 => 8888889
    | 6 => 1111111
    | 7 => 1111111
    | _ => 0
  | 5 => match j with
    | 6 => 1111111
    | 7 => 1111111
    | _ => 0
  | 6 => match j with
    | 7 => 8888889
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P2 P2 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12157 : checkList 12 csP12157 wtP12157 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P2 P2 C4` of degree 12. -/
def csP12158 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12158 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 8275862
    | 2 => 1379310
    | 3 => 1379310
    | 4 => 1379310
    | 5 => 1379310
    | 6 => 1379310
    | 7 => 1379310
    | 8 => 344828
    | 9 => 344828
    | 10 => 344828
    | 11 => 344828
    | _ => 0
  | 1 => match j with
    | 2 => 1379310
    | 3 => 1379310
    | 4 => 1379310
    | 5 => 1379310
    | 6 => 1379310
    | 7 => 1379310
    | 8 => 344828
    | 9 => 344828
    | 10 => 344828
    | 11 => 344828
    | _ => 0
  | 2 => match j with
    | 3 => 8275862
    | 4 => 1379310
    | 5 => 1379310
    | 6 => 1379310
    | 7 => 1379310
    | 8 => 344828
    | 9 => 344828
    | 10 => 344828
    | 11 => 344828
    | _ => 0
  | 3 => match j with
    | 4 => 1379310
    | 5 => 1379310
    | 6 => 1379310
    | 7 => 1379310
    | 8 => 344828
    | 9 => 344828
    | 10 => 344828
    | 11 => 344828
    | _ => 0
  | 4 => match j with
    | 5 => 8275862
    | 6 => 1379310
    | 7 => 1379310
    | 8 => 344828
    | 9 => 344828
    | 10 => 344828
    | 11 => 344828
    | _ => 0
  | 5 => match j with
    | 6 => 1379310
    | 7 => 1379310
    | 8 => 344828
    | 9 => 344828
    | 10 => 344828
    | 11 => 344828
    | _ => 0
  | 6 => match j with
    | 7 => 8275862
    | 8 => 344828
    | 9 => 344828
    | 10 => 344828
    | 11 => 344828
    | _ => 0
  | 7 => match j with
    | 8 => 344828
    | 9 => 344828
    | 10 => 344828
    | 11 => 344828
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P2 P2 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12158 : checkList 12 csP12158 wtP12158 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P2 P3 P3` of degree 12. -/
def csP12159 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 3, Comp.path 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12159 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 8571429
    | 2 => 1428571
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | 1 => match j with
    | 2 => 1428571
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | 2 => match j with
    | 3 => 8571429
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | 3 => match j with
    | 4 => 1428571
    | 5 => 1428571
    | _ => 0
  | 4 => match j with
    | 5 => 8571429
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P2 P3 P3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12159 : checkList 12 csP12159 wtP12159 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P2 P3 C3` of degree 12. -/
def csP12160 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12160 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 8000000
    | 2 => 2000000
    | 3 => 2000000
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 1 => match j with
    | 2 => 2000000
    | 3 => 2000000
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 2 => match j with
    | 3 => 8000000
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 3 => match j with
    | 4 => 2000000
    | 5 => 2000000
    | _ => 0
  | 4 => match j with
    | 5 => 8000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `P2 P2 P2 P3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12160 : checkList 12 csP12160 wtP12160 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P2 P2 P2 C3 C3` of degree 12. -/
def csP12161 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.cycle 3, Comp.cycle 3]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12161 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `P2 P2 P2 C3 C3`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12161 : checkList 12 csP12161 wtP12161 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
