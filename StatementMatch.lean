module
public import LeapsInBounds.Statements.BookRamsey
@[expose] public section


theorem Review.matchUpper :
    LeapsInBounds.BookRamsey.UpperBound 3 10 25 ↔
    (∀ G : SimpleGraph (Fin 25),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 25), s.card = 3 ∧
        ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 25), s.card = 10 ∧
        ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w)) := Iff.rfl
#print axioms Review.matchUpper

theorem Review.matchLower :
    LeapsInBounds.BookRamsey.LowerBound 3 10 25 ↔
    (∃ G : SimpleGraph (Fin 24),
      ¬ (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 24), s.card = 3 ∧
        ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∧
      ¬ (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 24), s.card = 10 ∧
        ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w)) := Iff.rfl
#print axioms Review.matchLower
