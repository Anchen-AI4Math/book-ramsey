/-
# Unconditional degree bounds `7 ≤ δ ≤ Δ ≤ 10` and `Δ ∈ {9, 10}` at order 25

Combines `BookRamseyDegreeTen.maximum_degree_le_ten` (`Δ ≤ 10`),
`BookRamseyMinSeven.minimum_degree_ge_seven_of_cap` (`7 ≤ δ` given `Δ ≤ 10`),
and `BookRamsey310Degree.degree_case_split` (`Δ = 9` or `HasRedDegreeTen`)
without any external sampling or certificate assumptions.
-/

module

public import LeapsInBounds.Proofs.BookRamseyDegreeTen
public import LeapsInBounds.Proofs.BookRamseyMinSeven
public import LeapsInBounds.Proofs.BookRamsey310Degree

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyDegreeBounds

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDegreeTen
open LeapsInBounds.Proofs.BookRamseyMinSeven
open LeapsInBounds.Proofs.BookRamsey310Degree

/-- Unconditional minimum red degree seven in any `(3, 10)`-avoiding colouring
of `K_{25}`. -/
theorem minimum_degree_ge_seven (A : Fin 25 → Fin 25 → ℤ) (h : Avoiding 2 9 A)
    (r : Fin 25) : 7 ≤ deg A r :=
  minimum_degree_ge_seven_of_cap A h (maximum_degree_le_ten A h) r

/-- Every vertex in an avoiding colouring of `K_{25}` has red degree between
seven and ten inclusive. -/
theorem degree_bounds_seven_to_ten (A : Fin 25 → Fin 25 → ℤ) (h : Avoiding 2 9 A)
    (r : Fin 25) : 7 ≤ deg A r ∧ deg A r ≤ 10 :=
  ⟨minimum_degree_ge_seven A h r, maximum_degree_le_ten A h r⟩

/-- Unconditional maximum red degree classification: either every vertex has red
degree at most nine (and some vertex has degree nine), or some vertex has red
degree ten. -/
theorem max_degree_nine_or_ten (A : Fin 25 → Fin 25 → ℤ) (h : Avoiding 2 9 A) :
    MaximumRedDegreeNine A ∨ HasRedDegreeTen A :=
  degree_case_split h (maximum_degree_le_ten A h)

/-- Explicit `(∀ r, deg A r ≤ 9) ∨ HasRedDegreeTen A` form of the maximum-degree
classification. -/
theorem max_degree_le_nine_or_has_ten (A : Fin 25 → Fin 25 → ℤ) (h : Avoiding 2 9 A) :
    (∀ r, deg A r ≤ 9) ∨ HasRedDegreeTen A := by
  rcases max_degree_nine_or_ten A h with h9 | h10
  · exact Or.inl h9.1
  · exact Or.inr h10

end LeapsInBounds.Proofs.BookRamseyDegreeBounds
