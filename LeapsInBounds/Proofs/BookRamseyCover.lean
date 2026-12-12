module

public import LeapsInBounds.Proofs.BookRamseyPageCaps

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyCover

open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyPageCaps

/-- The two local page bounds used by the graph, classification and encoding proofs. -/
abbrev PageCaps (s t : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∀ u v, G.Adj u v → (commonPages G u v).card < s) ∧
  (∀ u v, Gᶜ.Adj u v → (commonPages Gᶜ u v).card < t)

/-- Assemble a platform upper bound from a covering classification and a refutation
of each case. Cases may overlap. The refutations may use different checkers. -/
theorem upperBound_of_cover {s t n : ℕ} {Case : Type u}
    (inCase : Case → SimpleGraph (Fin n) → Prop)
    (cover : ∀ G, PageCaps s t G → ∃ i, inCase i G)
    (refute : ∀ i G, PageCaps s t G → inCase i G → False) :
    UpperBound s t n := by
  apply (upperBound_iff_no_page_caps s t n).2
  rintro ⟨G, red, blue⟩
  have caps : PageCaps s t G := ⟨red, blue⟩
  obtain ⟨i, hi⟩ := cover G caps
  exact refute i G caps hi

end LeapsInBounds.Proofs.BookRamseyCover
