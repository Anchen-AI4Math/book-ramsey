module
public import LeapsInBounds.Proofs.Book310.BookRamsey
public import LeapsInBounds.Proofs.BookRamsey310
public import LeapsInBounds.Proofs.BookRamseyCover
public import LeapsInBounds.Proofs.BookRamseyPaperCounts
public import LeapsInBounds.Proofs.BookRamseyMaxNine
public import LeapsInBounds.Proofs.BookRamsey310Classification
public import LeapsInBounds.Proofs.BookRamseyUpper25
public import LeapsInBounds.Proofs.Book310.SamplingIdentities
@[expose] public section


namespace BookRamsey

def seedGraph : SimpleGraph (Fin 24) where
  Adj i j := seed i j = true
  symm := ⟨fun i j h => (seed_simple.1 i j).symm.trans h⟩
  loopless := ⟨fun i h => by change seed i i = true at h; rw [seed_simple.2 i] at h; contradiction⟩

theorem platform_lower : LeapsInBounds.BookRamsey.LowerBound 3 10 25 := by
  refine ⟨seedGraph, ?_, ?_⟩
  · rintro ⟨i,j,edge,S,card,adj⟩
    have hij : i ≠ j := seedGraph.ne_of_adj edge
    have sub : S ⊆ pages seed true i j := by
      intro w hw
      obtain ⟨hi,hj⟩ := adj w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (seedGraph.ne_of_adj hi).symm,
        (seedGraph.ne_of_adj hj).symm, hi, hj⟩
    have hh := seed_caps i j hij
    change seed i j = true at edge
    rw [edge] at hh
    have hc := Finset.card_le_card sub
    rw [card] at hc
    exact (Nat.not_le_of_lt hh) hc
  · rintro ⟨i,j,edge,S,card,adj⟩
    have hij : i ≠ j := seedGraphᶜ.ne_of_adj edge
    have blue {a b : Fin 24} (h : seedGraphᶜ.Adj a b) : seed a b = false := by
      have hn : ¬ seed a b = true := h.2
      cases e : seed a b <;> simp_all
    have sub : S ⊆ pages seed false i j := by
      intro w hw
      obtain ⟨hi,hj⟩ := adj w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (seedGraphᶜ.ne_of_adj hi).symm,
        (seedGraphᶜ.ne_of_adj hj).symm, blue hi, blue hj⟩
    have hh := seed_caps i j hij
    rw [blue edge] at hh
    have hc := Finset.card_le_card sub
    rw [card] at hc
    exact (Nat.not_le_of_lt hh) hc

#print axioms platform_lower
#print axioms LeapsInBounds.Proofs.BookRamsey310.book_ramsey_3_10_upper
#print axioms LeapsInBounds.Proofs.BookRamseyMaxNine.max_nine_edge_counts
#print axioms LeapsInBounds.Proofs.BookRamsey310Degree.degree_case_split
#print axioms LeapsInBounds.Proofs.BookRamsey310Classification.root_normalization_complete
#print axioms LeapsInBounds.Proofs.BookRamseyUpper25.upper_bound_3_10_25_of_certificates
end BookRamsey
