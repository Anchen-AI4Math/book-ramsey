module

public import LeapsInBounds.Statements.BookRamsey

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyPageCaps

open LeapsInBounds.BookRamsey

/-- All possible pages of a book on the spine with endpoints `u` and `v`. -/
noncomputable def commonPages {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)

theorem avoids_iff_page_cap {n k : ℕ} (G : SimpleGraph (Fin n)) :
    ¬ HasBook G k ↔ ∀ u v, G.Adj u v → (commonPages G u v).card < k := by
  classical
  constructor
  · intro avoids u v edge
    by_contra! enough
    obtain ⟨pages, sub, size⟩ := Finset.exists_subset_card_eq enough
    apply avoids
    refine ⟨u, v, edge, pages, size, ?_⟩
    intro w hw
    exact (Finset.mem_filter.mp (sub hw)).2
  · intro cap book
    obtain ⟨u, v, edge, pages, size, adjacent⟩ := book
    have sub : pages ⊆ commonPages G u v := by
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adjacent w hw⟩
    exact (Nat.not_le_of_lt (cap u v edge)) (size ▸ Finset.card_le_card sub)

/-- The platform's upper-bound statement is equivalent to excluding exactly
the simultaneous page caps that are input to the computer-assisted proof. -/
theorem upperBound_iff_no_page_caps (s t n : ℕ) :
    UpperBound s t n ↔ ¬ ∃ G : SimpleGraph (Fin n),
      (∀ u v, G.Adj u v → (commonPages G u v).card < s) ∧
      (∀ u v, Gᶜ.Adj u v → (commonPages Gᶜ u v).card < t) := by
  classical
  constructor
  · rintro upper ⟨G, red, blue⟩
    exact (upper G).elim ((avoids_iff_page_cap G).2 red) ((avoids_iff_page_cap Gᶜ).2 blue)
  · intro excludes G
    by_contra avoids
    obtain ⟨hr, hb⟩ := not_or.mp avoids
    exact excludes ⟨G, (avoids_iff_page_cap G).1 hr, (avoids_iff_page_cap Gᶜ).1 hb⟩

end LeapsInBounds.Proofs.BookRamseyPageCaps
