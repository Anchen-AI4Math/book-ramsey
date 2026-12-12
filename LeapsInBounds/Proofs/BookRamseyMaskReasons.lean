module

public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import LeapsInBounds.Proofs.BookRamseyProfileTransport

@[expose] public section

/-!
# The two non-weighted reasons, as computable tests

A canonical profile is excluded either by a separating weighting
(`CanonicalSeparating`, see `BookRamseyMaskReflection`) or by one of the two
structural reasons:

* `InternalExcludedCanon d cs`: some off-diagonal term has negative capacity,
  so no attachment mask can satisfy it.  This module turns that existential
  statement into the computable test `internalB`, so that the 106 profiles of
  degree 12 that are excluded this way are dispatched by a single `decide`.
* `HandExcludedCanon d cs`: the hand inequality on the global invariants of the
  profile.  It contains no mask quantifier, so the one profile that needs it is
  discharged by `decide` on the statement itself.
-/

namespace LeapsInBounds.Proofs.BookRamseyMaskReasons

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection
open LeapsInBounds.Proofs.BookRamseyProfileTransport

/-- The canonical `internal` reason, as a computable test on the reflected
invariants. -/
def internalB (d : ℕ) (cs : List Comp) : Bool :=
  (List.range d).any fun i =>
    (List.range d).any fun j =>
      decide (i ≠ j) &&
        ((decide (canonAdjAux cs 0 i j = 1) && decide (2 < ccanB d cs i j + 1)) ||
          (decide (canonAdjAux cs 0 i j = 0) &&
            decide (9 < (d : ℤ) - 2 - dcanonB d cs i - dcanonB d cs j + ccanB d cs i j)))

/-- `internalB` witnesses `InternalExcludedCanon`. -/
theorem internalExcludedCanon_of_internalB {d : ℕ} {cs : List Comp}
    (h : internalB d cs = true) : InternalExcludedCanon d cs := by
  unfold internalB at h
  rw [List.any_eq_true] at h
  obtain ⟨i, hi, h⟩ := h
  rw [List.any_eq_true] at h
  obtain ⟨j, hj, h⟩ := h
  rw [Bool.and_eq_true] at h
  obtain ⟨hne, h⟩ := h
  rw [decide_eq_true_eq] at hne
  rw [Bool.or_eq_true] at h
  refine ⟨⟨i, List.mem_range.mp hi⟩, ⟨j, List.mem_range.mp hj⟩, ?_, ?_⟩
  · intro heq
    exact hne (congrArg Fin.val heq)
  · rcases h with h | h
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rw [decide_eq_true_eq] at h1 h2
      exact Or.inl ⟨by rw [canonAdj]; exact h1, by rw [ccan_eq_ccanB]; exact h2⟩
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rw [decide_eq_true_eq] at h1 h2
      exact Or.inr ⟨by rw [canonAdj]; exact h1,
        by rw [dcanon_eq_dcanonB, dcanon_eq_dcanonB, ccan_eq_ccanB]; exact h2⟩

end LeapsInBounds.Proofs.BookRamseyMaskReasons
