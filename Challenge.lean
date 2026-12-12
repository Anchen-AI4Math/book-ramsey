module
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card

/-! Statement only. No imports from the solution. Check both bounds for exactness. -/
public theorem Review.bookUpper :
    ∀ G : SimpleGraph (Fin 25),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 25), s.card = 3 ∧
        ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 25), s.card = 10 ∧
        ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) := by sorry

public theorem Review.bookLower :
    ∃ G : SimpleGraph (Fin 24),
      ¬ (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 24), s.card = 3 ∧
        ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∧
      ¬ (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 24), s.card = 10 ∧
        ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) := by sorry
