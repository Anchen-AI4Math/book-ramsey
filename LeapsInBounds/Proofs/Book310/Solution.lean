module
public import LeapsInBounds.Proofs.Book310.RamseyExact
@[expose] public section


theorem Review.bookUpper :
    ∀ G : SimpleGraph (Fin 25),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 25), s.card = 3 ∧
        ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 25), s.card = 10 ∧
        ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) := BookRamsey.upper_3_10_25

theorem Review.bookLower :
    ∃ G : SimpleGraph (Fin 24),
      ¬ (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 24), s.card = 3 ∧
        ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∧
      ¬ (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 24), s.card = 10 ∧
        ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) := BookRamsey.platform_lower

#print axioms Review.bookUpper
#print axioms Review.bookLower
