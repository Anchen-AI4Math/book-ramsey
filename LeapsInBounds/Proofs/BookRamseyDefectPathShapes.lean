module
public import LeapsInBounds.Proofs.BookRamseyDefectPathSides

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Within a side, positions 0..3 have only the leaf as attachment.
Positions 4 and 5 also have the centre as attachment. -/
abbrev Six := Fin 6 → Fin 6 → ℤ

def ordinary (R : Six) : Prop :=
    R 0 1 + R 0 2 + R 0 3 + R 0 4 + R 0 5 = 1 ∧
    R 0 1 + R 1 2 + R 1 3 + R 1 4 + R 1 5 = 1 ∧
    R 0 2 + R 1 2 + R 2 3 + R 2 4 + R 2 5 = 2 ∧
    R 0 3 + R 1 3 + R 2 3 + R 3 4 + R 3 5 = 2 ∧
    R 0 4 + R 1 4 + R 2 4 + R 3 4 + R 4 5 = 1 ∧
    R 0 5 + R 1 5 + R 2 5 + R 3 5 + R 4 5 = 1

def special (R : Six) : Prop :=
    R 0 1 + R 0 2 + R 0 3 + R 0 4 + R 0 5 = 1 ∧
    R 0 1 + R 1 2 + R 1 3 + R 1 4 + R 1 5 = 2 ∧
    R 0 2 + R 1 2 + R 2 3 + R 2 4 + R 2 5 = 2 ∧
    R 0 3 + R 1 3 + R 2 3 + R 3 4 + R 3 5 = 2 ∧
    R 0 4 + R 1 4 + R 2 4 + R 3 4 + R 4 5 = 0 ∧
    R 0 5 + R 1 5 + R 2 5 + R 3 5 + R 4 5 = 1

/-- A pair of disjoint three-vertex paths. -/
def fork (R : Six) : Prop :=
  (R 0 2 = 1 ∧ R 1 2 = 1 ∧ R 3 4 = 1 ∧ R 3 5 = 1) ∨
  (R 0 2 = 1 ∧ R 2 4 = 1 ∧ R 1 3 = 1 ∧ R 3 5 = 1) ∨
  (R 0 2 = 1 ∧ R 2 5 = 1 ∧ R 1 3 = 1 ∧ R 3 4 = 1) ∨
  (R 1 2 = 1 ∧ R 2 4 = 1 ∧ R 0 3 = 1 ∧ R 3 5 = 1) ∨
  (R 1 2 = 1 ∧ R 2 5 = 1 ∧ R 0 3 = 1 ∧ R 3 4 = 1) ∨
  (R 2 4 = 1 ∧ R 2 5 = 1 ∧ R 0 3 = 1 ∧ R 1 3 = 1)

/-- A four-vertex path and a disjoint edge. The edge cannot be 4--5. -/
def chain (R : Six) : Prop :=
  (R 0 1 = 1 ∧ R 2 4 = 1 ∧ R 2 3 = 1 ∧ R 3 5 = 1) ∨
  (R 0 1 = 1 ∧ R 2 5 = 1 ∧ R 2 3 = 1 ∧ R 3 4 = 1) ∨
  (R 0 4 = 1 ∧ R 1 2 = 1 ∧ R 2 3 = 1 ∧ R 3 5 = 1) ∨
  (R 0 4 = 1 ∧ R 2 5 = 1 ∧ R 2 3 = 1 ∧ R 1 3 = 1) ∨
  (R 0 5 = 1 ∧ R 1 2 = 1 ∧ R 2 3 = 1 ∧ R 3 4 = 1) ∨
  (R 0 5 = 1 ∧ R 2 4 = 1 ∧ R 2 3 = 1 ∧ R 1 3 = 1) ∨
  (R 1 4 = 1 ∧ R 0 2 = 1 ∧ R 2 3 = 1 ∧ R 3 5 = 1) ∨
  (R 1 4 = 1 ∧ R 2 5 = 1 ∧ R 2 3 = 1 ∧ R 0 3 = 1) ∨
  (R 1 5 = 1 ∧ R 0 2 = 1 ∧ R 2 3 = 1 ∧ R 3 4 = 1) ∨
  (R 1 5 = 1 ∧ R 2 4 = 1 ∧ R 2 3 = 1 ∧ R 0 3 = 1)

/-- A five-vertex path from 0 to 5, plus the isolated vertex 4. -/
def line (R : Six) : Prop :=
  (R 0 1 = 1 ∧ R 1 2 = 1 ∧ R 2 3 = 1 ∧ R 3 5 = 1) ∨
  (R 0 1 = 1 ∧ R 1 3 = 1 ∧ R 2 3 = 1 ∧ R 2 5 = 1) ∨
  (R 0 2 = 1 ∧ R 1 2 = 1 ∧ R 1 3 = 1 ∧ R 3 5 = 1) ∨
  (R 0 2 = 1 ∧ R 2 3 = 1 ∧ R 1 3 = 1 ∧ R 1 5 = 1) ∨
  (R 0 3 = 1 ∧ R 1 3 = 1 ∧ R 1 2 = 1 ∧ R 2 5 = 1) ∨
  (R 0 3 = 1 ∧ R 2 3 = 1 ∧ R 1 2 = 1 ∧ R 1 5 = 1)

theorem ordinary_shape (R : Six) (bit : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1)
    (H : ordinary R) (hd : R 4 5 = 0) : fork R ∨ chain R := by
  unfold ordinary at H
  have h01 := bit 0 1
  have h02 := bit 0 2
  have h03 := bit 0 3
  have h04 := bit 0 4
  have h05 := bit 0 5
  have h12 := bit 1 2
  have h13 := bit 1 3
  have h14 := bit 1 4
  have h15 := bit 1 5
  have h23 := bit 2 3
  have h24 := bit 2 4
  have h25 := bit 2 5
  have h34 := bit 3 4
  have h35 := bit 3 5
  have h45 := bit 4 5
  have cut : R 0 1 + R 0 4 + R 0 5 + R 1 4 + R 1 5 = R 2 3 := by omega
  by_cases he : R 2 3 = 0
  · left; unfold fork
    have h : R 0 2 + R 1 2 + R 2 4 + R 2 5 = 2 := by omega
    by_cases h₁ : R 0 2 = 1
    · by_cases h₂ : R 1 2 = 1
      · exact Or.inl (by omega)
      by_cases h₃ : R 2 4 = 1
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    by_cases h₂ : R 1 2 = 1
    · by_cases h₃ : R 2 4 = 1
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  right; unfold chain
  have h : R 0 1 = 1 ∨ R 0 4 = 1 ∨ R 0 5 = 1 ∨ R 1 4 = 1 ∨ R 1 5 = 1 := by omega
  rcases h with h|h|h|h|h
  · by_cases ha : R 2 4 = 1
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · by_cases ha : R 1 2 = 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · by_cases ha : R 1 2 = 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · by_cases ha : R 0 2 = 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · by_cases ha : R 0 2 = 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))

theorem special_shape (R : Six) (bit : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1)
    (H : special R) (ht : R 1 2 + R 1 3 + R 2 3 ≤ 2) : line R := by
  unfold special at H
  have h01 := bit 0 1
  have h02 := bit 0 2
  have h03 := bit 0 3
  have h04 := bit 0 4
  have h05 := bit 0 5
  have h12 := bit 1 2
  have h13 := bit 1 3
  have h14 := bit 1 4
  have h15 := bit 1 5
  have h23 := bit 2 3
  have h24 := bit 2 4
  have h25 := bit 2 5
  have h34 := bit 3 4
  have h35 := bit 3 5
  have h45 := bit 4 5
  have he : R 0 1 = 1 ∨ R 0 2 = 1 ∨ R 0 3 = 1 := by omega
  unfold line
  rcases he with he|he|he
  · by_cases ha : R 1 2 = 1
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · by_cases ha : R 1 2 = 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · by_cases ha : R 1 3 = 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

#print axioms ordinary_shape
#print axioms special_shape
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
