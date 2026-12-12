module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection

/-- The canonical profile `P6 P6` of degree 12. -/
def csP12227 : List Comp := [Comp.path 6, Comp.path 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12227 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 3202614
    | 2 => 2156863
    | 4 => 522876
    | 7 => 522876
    | 10 => 522876
    | _ => 0
  | 1 => match j with
    | 2 => 2418301
    | 3 => 261438
    | 4 => 1176471
    | 5 => 522876
    | 6 => 522876
    | 7 => 1176471
    | 8 => 261438
    | 9 => 261438
    | 10 => 1176471
    | 11 => 522876
    | _ => 0
  | 2 => match j with
    | 4 => 261438
    | 7 => 261438
    | 10 => 261438
    | _ => 0
  | 3 => match j with
    | 4 => 2418301
    | 5 => 2156863
    | 7 => 261438
    | 10 => 261438
    | _ => 0
  | 4 => match j with
    | 5 => 3202614
    | 6 => 522876
    | 7 => 1176471
    | 8 => 261438
    | 9 => 261438
    | 10 => 1176471
    | 11 => 522876
    | _ => 0
  | 5 => match j with
    | 7 => 522876
    | 10 => 522876
    | _ => 0
  | 6 => match j with
    | 7 => 3202614
    | 8 => 2156863
    | 10 => 522876
    | _ => 0
  | 7 => match j with
    | 8 => 2418301
    | 9 => 261438
    | 10 => 1176471
    | 11 => 522876
    | _ => 0
  | 8 => match j with
    | 10 => 261438
    | _ => 0
  | 9 => match j with
    | 10 => 2418301
    | 11 => 2156863
    | _ => 0
  | 10 => match j with
    | 11 => 3202614
    | _ => 0
  | _ => 0

/- The reflected certificate of `P6 P6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12227 : checkList 12 csP12227 wtP12227 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P6 C6` of degree 12. -/
def csP12228 : List Comp := [Comp.path 6, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12228 (i j : ℕ) : ℕ :=
  match i with
  | 2 => match j with
    | 3 => 5614035
    | 6 => 877193
    | 7 => 877193
    | 8 => 877193
    | 9 => 877193
    | 10 => 877193
    | 11 => 877193
    | _ => 0
  | 3 => match j with
    | 6 => 877193
    | 7 => 877193
    | 8 => 877193
    | 9 => 877193
    | 10 => 877193
    | 11 => 877193
    | _ => 0
  | 6 => match j with
    | 7 => 2105263
    | 8 => 1403509
    | 10 => 1403509
    | 11 => 2105263
    | _ => 0
  | 7 => match j with
    | 8 => 2105263
    | 9 => 1403509
    | 11 => 1403509
    | _ => 0
  | 8 => match j with
    | 9 => 2105263
    | 10 => 1403509
    | _ => 0
  | 9 => match j with
    | 10 => 2105263
    | 11 => 1403509
    | _ => 0
  | 10 => match j with
    | 11 => 2105263
    | _ => 0
  | _ => 0

/- The reflected certificate of `P6 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12228 : checkList 12 csP12228 wtP12228 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C6 C6` of degree 12. -/
def csP12229 : List Comp := [Comp.cycle 6, Comp.cycle 6]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12229 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 6000000
    | 2 => 4000000
    | 4 => 4000000
    | 5 => 6000000
    | _ => 0
  | 1 => match j with
    | 2 => 6000000
    | 3 => 4000000
    | 5 => 4000000
    | _ => 0
  | 2 => match j with
    | 3 => 6000000
    | 4 => 4000000
    | _ => 0
  | 3 => match j with
    | 4 => 6000000
    | 5 => 4000000
    | _ => 0
  | 4 => match j with
    | 5 => 6000000
    | _ => 0
  | 6 => match j with
    | 7 => 6000000
    | 8 => 4000000
    | 10 => 4000000
    | 11 => 6000000
    | _ => 0
  | 7 => match j with
    | 8 => 6000000
    | 9 => 4000000
    | 11 => 4000000
    | _ => 0
  | 8 => match j with
    | 9 => 6000000
    | 10 => 4000000
    | _ => 0
  | 9 => match j with
    | 10 => 6000000
    | 11 => 4000000
    | _ => 0
  | 10 => match j with
    | 11 => 6000000
    | _ => 0
  | _ => 0

/- The reflected certificate of `C6 C6`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12229 : checkList 12 csP12229 wtP12229 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `P12` of degree 12. -/
def csP12230 : List Comp := [Comp.path 12]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12230 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 1458231
    | 2 => 977603
    | 10 => 88279
    | _ => 0
  | 1 => match j with
    | 2 => 1804806
    | 3 => 508419
    | 4 => 245218
    | 5 => 410332
    | 6 => 410332
    | 7 => 245218
    | 8 => 475723
    | 9 => 156940
    | 11 => 88279
    | _ => 0
  | 2 => match j with
    | 3 => 895864
    | 4 => 617950
    | 5 => 173288
    | 6 => 173288
    | 10 => 156940
    | _ => 0
  | 3 => match j with
    | 4 => 617950
    | 5 => 68661
    | 6 => 68661
    | 10 => 475723
    | _ => 0
  | 4 => match j with
    | 5 => 496976
    | 10 => 245218
    | _ => 0
  | 5 => match j with
    | 6 => 935099
    | 8 => 68661
    | 9 => 173288
    | 10 => 410332
    | _ => 0
  | 6 => match j with
    | 7 => 496976
    | 8 => 68661
    | 9 => 173288
    | 10 => 410332
    | _ => 0
  | 7 => match j with
    | 8 => 617950
    | 9 => 617950
    | 10 => 245218
    | _ => 0
  | 8 => match j with
    | 9 => 895864
    | 10 => 508419
    | _ => 0
  | 9 => match j with
    | 10 => 1804806
    | 11 => 977603
    | _ => 0
  | 10 => match j with
    | 11 => 1458231
    | _ => 0
  | _ => 0

/- The reflected certificate of `P12`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12230 : checkList 12 csP12230 wtP12230 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

/-- The canonical profile `C12` of degree 12. -/
def csP12231 : List Comp := [Comp.cycle 12]

/-- Its certificate weighting on the pairs `i ≤ j` of `Fin 12`. -/
def wtP12231 (i j : ℕ) : ℕ :=
  match i with
  | 0 => match j with
    | 1 => 6060606
    | 2 => 3333333
    | 3 => 606061
    | 4 => 606061
    | 5 => 606061
    | 6 => 606061
    | 7 => 606061
    | 8 => 606061
    | 9 => 606061
    | 10 => 3333333
    | 11 => 6060606
    | _ => 0
  | 1 => match j with
    | 2 => 6060606
    | 3 => 3333333
    | 4 => 606061
    | 5 => 606061
    | 6 => 606061
    | 7 => 606061
    | 8 => 606061
    | 9 => 606061
    | 10 => 606061
    | 11 => 3333333
    | _ => 0
  | 2 => match j with
    | 3 => 6060606
    | 4 => 3333333
    | 5 => 606061
    | 6 => 606061
    | 7 => 606061
    | 8 => 606061
    | 9 => 606061
    | 10 => 606061
    | 11 => 606061
    | _ => 0
  | 3 => match j with
    | 4 => 6060606
    | 5 => 3333333
    | 6 => 606061
    | 7 => 606061
    | 8 => 606061
    | 9 => 606061
    | 10 => 606061
    | 11 => 606061
    | _ => 0
  | 4 => match j with
    | 5 => 6060606
    | 6 => 3333333
    | 7 => 606061
    | 8 => 606061
    | 9 => 606061
    | 10 => 606061
    | 11 => 606061
    | _ => 0
  | 5 => match j with
    | 6 => 6060606
    | 7 => 3333333
    | 8 => 606061
    | 9 => 606061
    | 10 => 606061
    | 11 => 606061
    | _ => 0
  | 6 => match j with
    | 7 => 6060606
    | 8 => 3333333
    | 9 => 606061
    | 10 => 606061
    | 11 => 606061
    | _ => 0
  | 7 => match j with
    | 8 => 6060606
    | 9 => 3333333
    | 10 => 606061
    | 11 => 606061
    | _ => 0
  | 8 => match j with
    | 9 => 6060606
    | 10 => 3333333
    | 11 => 606061
    | _ => 0
  | 9 => match j with
    | 10 => 6060606
    | 11 => 3333333
    | _ => 0
  | 10 => match j with
    | 11 => 6060606
    | _ => 0
  | _ => 0

/- The reflected certificate of `C12`, in blocks of 256 masks. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 0 in
theorem certP12231 : checkList 12 csP12231 wtP12231 12 (List.range (2 ^ 12)) = true := by
  have h : (2 ^ 12 : ℕ) = 256 * 16 := by decide
  rw [h]
  refine checkList_range_of_chunks (step := 256) (n := 16) ?_
  intro i hi
  interval_cases i <;> decide +kernel

end LeapsInBounds.Proofs.MaskCerts
