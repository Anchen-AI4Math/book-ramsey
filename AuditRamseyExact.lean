module
public import LeapsInBounds.Proofs.Book310.RamseyExact
@[expose] public section


open BookRamsey
open LeapsInBounds.Proofs.BookRamseyDefectQuotient

#check PathPair.exclude
#check Triad.exclude
#check SevenDesigns.closed
#check upper_3_10_25
#check ramsey_3_10
#print BookRamsey.Ramsey
#print BookRamsey.Forces
#print BookRamsey.HasBook
#print BookRamsey.ramsey_3_10
#print axioms exclude_110
#print axioms PathPair.exclude
#print axioms Triad.exclude
#print axioms TwoDesigns.closed
#print axioms SevenDesigns.closed
#print axioms platform_lower
#print axioms upper_3_10_25
#print axioms ramsey_3_10

example : BookRamsey.Ramsey 3 10 = 25 := BookRamsey.ramsey_3_10

example : ∀ G : SimpleGraph (Fin 25),
    (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 25), s.card = 3 ∧
      ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
    (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 25), s.card = 10 ∧
      ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) := BookRamsey.upper_3_10_25
