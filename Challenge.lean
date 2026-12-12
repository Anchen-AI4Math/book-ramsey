module
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card

/-! # The book Ramsey number for three and ten pages

A book is a spine with distinct common neighbours. Their mutual edges are unrestricted.
The first theorem forces a red three-page book or blue ten-page book on 25 vertices.
The second supplies a graph avoiding both on 24 vertices. By restriction the least
forcing order is therefore exactly 25. -/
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
