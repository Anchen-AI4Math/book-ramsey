module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `C3 C4 P5` of degree 12. -/
def csP12211 : List Comp := [Comp.cycle 3, Comp.cycle 4, Comp.path 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12211 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | _ => 0
  | 1 => match j with
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
    | _ => 0
  | 2 => match j with
    | 3 => 1428571
    | 4 => 1428571
    | 5 => 1428571
    | 6 => 1428571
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
  | _ => 0

/- The reflected certificate of `C3 C4 P5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12211 : checkList 12 csP12211 wtP12211 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 C4 C5` of degree 12. -/
def csP12212 : List Comp := [Comp.cycle 3, Comp.cycle 4, Comp.cycle 5]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12212 (i j : ℕ) : ℕ :=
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

/- The reflected certificate of `C3 C4 C5`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12212 : checkList 12 csP12212 wtP12212 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 P9` of degree 12. -/
def csP12213 : List Comp := [Comp.cycle 3, Comp.path 9]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12213 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 555556
    | 4 => 555556
    | 5 => 555556
    | 6 => 555556
    | 8 => 555556
    | 9 => 555556
    | 10 => 555556
    | 11 => 555556
    | _ => 0
  | 1 => match j with
    | 3 => 555556
    | 4 => 555556
    | 5 => 555556
    | 6 => 555556
    | 8 => 555556
    | 9 => 555556
    | 10 => 555556
    | 11 => 555556
    | _ => 0
  | 2 => match j with
    | 3 => 555556
    | 4 => 555556
    | 5 => 555556
    | 6 => 555556
    | 8 => 555556
    | 9 => 555556
    | 10 => 555556
    | 11 => 555556
    | _ => 0
  | 3 => match j with
    | 4 => 1111111
    | _ => 0
  | 4 => match j with
    | 5 => 2777778
    | _ => 0
  | 5 => match j with
    | 6 => 1111111
    | _ => 0
  | 6 => match j with
    | 7 => 2777778
    | _ => 0
  | 7 => match j with
    | 8 => 2777778
    | _ => 0
  | 8 => match j with
    | 9 => 1111111
    | _ => 0
  | 9 => match j with
    | 10 => 2777778
    | _ => 0
  | 10 => match j with
    | 11 => 1111111
    | _ => 0
  | _ => 0

/- The reflected certificate of `C3 P9`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12213 : checkList 12 csP12213 wtP12213 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C3 C9` of degree 12. -/
def csP12214 : List Comp := [Comp.cycle 3, Comp.cycle 9]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12214 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 3 => 2500000
    | 4 => 2500000
    | 5 => 2500000
    | 6 => 2500000
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 1 => match j with
    | 3 => 2500000
    | 4 => 2500000
    | 5 => 2500000
    | 6 => 2500000
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 2 => match j with
    | 3 => 2500000
    | 4 => 2500000
    | 5 => 2500000
    | 6 => 2500000
    | 7 => 2500000
    | 8 => 2500000
    | 9 => 2500000
    | 10 => 2500000
    | 11 => 2500000
    | _ => 0
  | 3 => match j with
    | 4 => 7500000
    | 11 => 7500000
    | _ => 0
  | 4 => match j with
    | 5 => 7500000
    | _ => 0
  | 5 => match j with
    | 6 => 7500000
    | _ => 0
  | 6 => match j with
    | 7 => 7500000
    | _ => 0
  | 7 => match j with
    | 8 => 7500000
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

/- The reflected certificate of `C3 C9`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12214 : checkList 12 csP12214 wtP12214 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P4 P4 P4` of degree 12. -/
def csP12215 : List Comp := [Comp.path 4, Comp.path 4, Comp.path 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12215 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 5224274
    | 2 => 580475
    | 3 => 1266491
    | 4 => 1266491
    | 5 => 1345646
    | 6 => 1345646
    | 7 => 1266491
    | 8 => 1266491
    | 9 => 1345646
    | 10 => 1345646
    | 11 => 1266491
    | _ => 0
  | 1 => match j with
    | 3 => 580475
    | 4 => 1345646
    | 5 => 1583113
    | 6 => 1583113
    | 7 => 1345646
    | 8 => 1345646
    | 9 => 1583113
    | 10 => 1583113
    | 11 => 1345646
    | _ => 0
  | 2 => match j with
    | 3 => 5224274
    | 4 => 1345646
    | 5 => 1583113
    | 6 => 1583113
    | 7 => 1345646
    | 8 => 1345646
    | 9 => 1583113
    | 10 => 1583113
    | 11 => 1345646
    | _ => 0
  | 3 => match j with
    | 4 => 1266491
    | 5 => 1345646
    | 6 => 1345646
    | 7 => 1266491
    | 8 => 1266491
    | 9 => 1345646
    | 10 => 1345646
    | 11 => 1266491
    | _ => 0
  | 4 => match j with
    | 5 => 5224274
    | 6 => 580475
    | 7 => 1266491
    | 8 => 1266491
    | 9 => 1345646
    | 10 => 1345646
    | 11 => 1266491
    | _ => 0
  | 5 => match j with
    | 7 => 580475
    | 8 => 1345646
    | 9 => 1583113
    | 10 => 1583113
    | 11 => 1345646
    | _ => 0
  | 6 => match j with
    | 7 => 5224274
    | 8 => 1345646
    | 9 => 1583113
    | 10 => 1583113
    | 11 => 1345646
    | _ => 0
  | 7 => match j with
    | 8 => 1266491
    | 9 => 1345646
    | 10 => 1345646
    | 11 => 1266491
    | _ => 0
  | 8 => match j with
    | 9 => 5224274
    | 10 => 580475
    | 11 => 1266491
    | _ => 0
  | 9 => match j with
    | 11 => 580475
    | _ => 0
  | 10 => match j with
    | 11 => 5224274
    | _ => 0
  | _ => 0

/- The reflected certificate of `P4 P4 P4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12215 : checkList 12 csP12215 wtP12215 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P4 P4 C4` of degree 12. -/
def csP12216 : List Comp := [Comp.path 4, Comp.path 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12216 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 238095
    | 3 => 476190
    | 4 => 476190
    | 7 => 476190
    | _ => 0
  | 1 => match j with
    | 2 => 2380952
    | 8 => 714286
    | 9 => 714286
    | 10 => 714286
    | 11 => 714286
    | _ => 0
  | 2 => match j with
    | 3 => 238095
    | 8 => 714286
    | 9 => 714286
    | 10 => 714286
    | 11 => 714286
    | _ => 0
  | 3 => match j with
    | 4 => 476190
    | 7 => 476190
    | _ => 0
  | 4 => match j with
    | 5 => 238095
    | 7 => 476190
    | _ => 0
  | 5 => match j with
    | 6 => 2380952
    | 8 => 714286
    | 9 => 714286
    | 10 => 714286
    | 11 => 714286
    | _ => 0
  | 6 => match j with
    | 7 => 238095
    | 8 => 714286
    | 9 => 714286
    | 10 => 714286
    | 11 => 714286
    | _ => 0
  | 8 => match j with
    | 9 => 1904762
    | 10 => 4285714
    | 11 => 1904762
    | _ => 0
  | 9 => match j with
    | 10 => 1904762
    | 11 => 4285714
    | _ => 0
  | 10 => match j with
    | 11 => 1904762
    | _ => 0
  | _ => 0

/- The reflected certificate of `P4 P4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12216 : checkList 12 csP12216 wtP12216 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P4 C4 C4` of degree 12. -/
def csP12217 : List Comp := [Comp.path 4, Comp.cycle 4, Comp.cycle 4]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12217 (i j : ℕ) : ℕ :=
  match i with
  | 4 => match j with
    | 5 => 5000000
    | 6 => 5000000
    | 7 => 5000000
    | _ => 0
  | 5 => match j with
    | 6 => 5000000
    | 7 => 5000000
    | _ => 0
  | 6 => match j with
    | 7 => 5000000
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

/- The reflected certificate of `P4 C4 C4`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12217 : checkList 12 csP12217 wtP12217 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P4 P8` of degree 12. -/
def csP12218 : List Comp := [Comp.path 4, Comp.path 8]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12218 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 1039339
    | 2 => 986645
    | 5 => 379758
    | 10 => 379758
    | _ => 0
  | 1 => match j with
    | 2 => 1857000
    | 3 => 986645
    | 4 => 188971
    | 5 => 823113
    | 6 => 408831
    | 7 => 20896
    | 8 => 20896
    | 9 => 408831
    | 10 => 823113
    | 11 => 188971
    | _ => 0
  | 2 => match j with
    | 3 => 1039339
    | 4 => 188971
    | 5 => 823113
    | 6 => 408831
    | 7 => 20896
    | 8 => 20896
    | 9 => 408831
    | 10 => 823113
    | 11 => 188971
    | _ => 0
  | 3 => match j with
    | 5 => 379758
    | 10 => 379758
    | _ => 0
  | 4 => match j with
    | 5 => 899428
    | 6 => 649587
    | 7 => 287999
    | 8 => 287999
    | _ => 0
  | 5 => match j with
    | 6 => 1158354
    | 7 => 85400
    | 8 => 380667
    | _ => 0
  | 6 => match j with
    | 7 => 181703
    | _ => 0
  | 7 => match j with
    | 8 => 652312
    | 10 => 380667
    | 11 => 287999
    | _ => 0
  | 8 => match j with
    | 9 => 181703
    | 10 => 85400
    | 11 => 287999
    | _ => 0
  | 9 => match j with
    | 10 => 1158354
    | 11 => 649587
    | _ => 0
  | 10 => match j with
    | 11 => 899428
    | _ => 0
  | _ => 0

/- The reflected certificate of `P4 P8`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12218 : checkList 12 csP12218 wtP12218 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
