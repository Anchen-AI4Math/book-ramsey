module

public import LeapsInBounds.Proofs.BookRamseyProfileTransport

@[expose] public section

/-!
# The unified legality condition and the absence of aggregated rows

Two facts observed while comparing `verification/check_profiles.py` with
`theory/replay_profiles.py` are recorded here as kernel theorems, because they
simplify the canonical-profile layer of `BookRamseyProfileTransport`.

* **The legality condition is the same for the four root degrees.**
  `allowed` bounds the size of an attachment mask by
  `|m| + max 0 (14 − |S|) ≤ |S|`.  `legal_card_iff` shows that this is
  equivalent to `|m| ≤ |S| − max 0 (14 − |S|)`, and `legal_card_twelve`,
  `legal_card_eleven`, `legal_card_ten`, `legal_card_nine` evaluate it at the
  four root degrees: `|m| ≤ 10 / 8 / 6 / 4`.  `allowed_card_le_*` then read the
  bound off the actual predicate `allowed`.

* **The two aggregated budget rows of `theory/attachment-count.md` are not
  needed.**  A weighting is *local* when it is supported on the vertex terms
  `u = w` and on the pair terms `u < w`, so that the term of an unordered pair
  is counted once, exactly as the two checkers do.  `charge_eq_local` and
  `budget_eq_local` rewrite `charge` and `budget` as the checkers' single sums
  over unordered pairs, and `exclude_of_local_weighting` shows that the
  separation inequality in that form already excludes the rooted neighbourhood.
  The keys `cross@{a}` and `T@{a}` of the checkers never occur in the three
  issued certificates, which is why no aggregated row is formalised.
-/

namespace LeapsInBounds.Proofs.BookRamseyLegalityRows

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyAttachmentCertificates

/-! ### The unified legality condition -/

/-- **The unified legality condition.**  For every root degree `d`, the bound
that the two checkers impose on the size `k` of an attachment mask,
`k + max 0 (14 − d) ≤ d`, is equivalent to `k ≤ d − max 0 (14 − d)`. -/
theorem legal_card_iff {d k : ℤ} : k + max 0 (14 - d) ≤ d ↔ k ≤ d - max 0 (14 - d) := by omega

theorem legal_card_twelve {k : ℤ} : k + max 0 (14 - (12 : ℤ)) ≤ 12 ↔ k ≤ 10 := by
  have h : max 0 (14 - (12 : ℤ)) = 2 := by decide
  rw [h]
  omega

theorem legal_card_eleven {k : ℤ} : k + max 0 (14 - (11 : ℤ)) ≤ 11 ↔ k ≤ 8 := by
  have h : max 0 (14 - (11 : ℤ)) = 3 := by decide
  rw [h]
  omega

theorem legal_card_ten {k : ℤ} : k + max 0 (14 - (10 : ℤ)) ≤ 10 ↔ k ≤ 6 := by
  have h : max 0 (14 - (10 : ℤ)) = 4 := by decide
  rw [h]
  omega

theorem legal_card_nine {k : ℤ} : k + max 0 (14 - (9 : ℤ)) ≤ 9 ↔ k ≤ 4 := by
  have h : max 0 (14 - (9 : ℤ)) = 5 := by decide
  rw [h]
  omega

/-- The size bound that `allowed` imposes, with the size of `S` replaced by the
root degree `d`. -/
theorem allowed_card_bound {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    {m : Finset (Fin 25)} {d : ℕ} (hd : S.card = d) (hall : allowed A S m) :
    (m.card : ℤ) + max 0 (14 - (d : ℤ)) ≤ (d : ℤ) := by
  have h := hall.2.1
  have hcast : (S.card : ℤ) = (d : ℤ) := by exact_mod_cast hd
  rwa [hcast] at h

theorem allowed_card_le_ten {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    {m : Finset (Fin 25)} (hd : S.card = 12) (hall : allowed A S m) : m.card ≤ 10 := by
  have h := allowed_card_bound hd hall
  have h12 : max 0 (14 - ((12 : ℕ) : ℤ)) = 2 := by decide
  rw [h12] at h
  omega

theorem allowed_card_le_eight {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    {m : Finset (Fin 25)} (hd : S.card = 11) (hall : allowed A S m) : m.card ≤ 8 := by
  have h := allowed_card_bound hd hall
  have h11 : max 0 (14 - ((11 : ℕ) : ℤ)) = 3 := by decide
  rw [h11] at h
  omega

theorem allowed_card_le_six {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    {m : Finset (Fin 25)} (hd : S.card = 10) (hall : allowed A S m) : m.card ≤ 6 := by
  have h := allowed_card_bound hd hall
  have h10 : max 0 (14 - ((10 : ℕ) : ℤ)) = 4 := by decide
  rw [h10] at h
  omega

theorem allowed_card_le_four {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    {m : Finset (Fin 25)} (hd : S.card = 9) (hall : allowed A S m) : m.card ≤ 4 := by
  have h := allowed_card_bound hd hall
  have h9 : max 0 (14 - ((9 : ℕ) : ℤ)) = 5 := by decide
  rw [h9] at h
  omega

/-! ### Local weightings: no aggregated rows -/

/-- A weighting is *local* when it is supported on the vertex terms `u = w` and
on the pair terms `u < w`, so that the term of an unordered pair is counted once.
This is the shape of the weightings that `verification/check_profiles.py` and
`theory/replay_profiles.py` emit. -/
def LocalWeights (wt : Fin 25 → Fin 25 → ℕ) : Prop :=
  ∀ u w : Fin 25, w < u → wt u w = 0

/-- The inner sum of `charge` splits into the pairs `u < w` and the diagonal. -/
theorem sum_local {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    (wt : Fin 25 → Fin 25 → ℕ) (hloc : LocalWeights wt) (m : Finset (Fin 25)) (u : Fin 25)
    (hu : u ∈ S) :
    (∑ w ∈ S, (wt u w : ℤ) * termSat A m u w) =
      (∑ w ∈ S.filter (fun w => u < w), (wt u w : ℤ) * termSat A m u w) +
        (wt u u : ℤ) * termSat A m u u := by
  have hsplit : (∑ w ∈ S, (wt u w : ℤ) * termSat A m u w) =
      (∑ w ∈ S.filter (fun w => u < w), (wt u w : ℤ) * termSat A m u w) +
        (∑ w ∈ S.filter (fun w => ¬ u < w), (wt u w : ℤ) * termSat A m u w) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun w => u < w)
      (fun w => (wt u w : ℤ) * termSat A m u w)]
  rw [hsplit]
  have hdiag : (∑ w ∈ S.filter (fun w => ¬ u < w), (wt u w : ℤ) * termSat A m u w) =
      (wt u u : ℤ) * termSat A m u u := by
    refine Finset.sum_eq_single u ?_ ?_
    · intro w hw hwu
      have hlt : w < u := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hw).2) hwu
      rw [hloc u w hlt, Nat.cast_zero, zero_mul]
    · intro hu'
      exact absurd (Finset.mem_filter.mpr ⟨hu, not_lt.mpr le_rfl⟩) hu'
  rw [hdiag]

/-- **The charge of a local weighting is the checkers' single sum.** -/
theorem charge_eq_local {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    (wt : Fin 25 → Fin 25 → ℕ) (hloc : LocalWeights wt) (m : Finset (Fin 25)) :
    charge A S wt m =
      (∑ u ∈ S, (wt u u : ℤ) * termSat A m u u) +
        (∑ u ∈ S, ∑ w ∈ S.filter (fun w => u < w), (wt u w : ℤ) * termSat A m u w) := by
  unfold charge
  rw [Finset.sum_congr rfl (fun u hu => sum_local wt hloc m u hu), Finset.sum_add_distrib]
  ring

/-- **The budget of a local weighting is the checkers' single sum.** -/
theorem budget_eq_local {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    (wt : Fin 25 → Fin 25 → ℕ) (hloc : LocalWeights wt) :
    budget A S wt =
      (∑ u ∈ S, (wt u u : ℤ) * termCap A S u u) +
        (∑ u ∈ S, ∑ w ∈ S.filter (fun w => u < w), (wt u w : ℤ) * termCap A S u w) := by
  unfold budget
  have hinner (u : Fin 25) (hu : u ∈ S) :
      (∑ w ∈ S, (wt u w : ℤ) * termCap A S u w) =
        (∑ w ∈ S.filter (fun w => u < w), (wt u w : ℤ) * termCap A S u w) +
          (wt u u : ℤ) * termCap A S u u := by
    have hsplit : (∑ w ∈ S, (wt u w : ℤ) * termCap A S u w) =
        (∑ w ∈ S.filter (fun w => u < w), (wt u w : ℤ) * termCap A S u w) +
          (∑ w ∈ S.filter (fun w => ¬ u < w), (wt u w : ℤ) * termCap A S u w) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun w => u < w)
        (fun w => (wt u w : ℤ) * termCap A S u w)]
    rw [hsplit]
    have hdiag : (∑ w ∈ S.filter (fun w => ¬ u < w), (wt u w : ℤ) * termCap A S u w) =
        (wt u u : ℤ) * termCap A S u u := by
      refine Finset.sum_eq_single u ?_ ?_
      · intro w hw hwu
        have hlt : w < u := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hw).2) hwu
        rw [hloc u w hlt, Nat.cast_zero, zero_mul]
      · intro hu'
        exact absurd (Finset.mem_filter.mpr ⟨hu, not_lt.mpr le_rfl⟩) hu'
    rw [hdiag]
  rw [Finset.sum_congr rfl (fun u hu => hinner u hu), Finset.sum_add_distrib]
  ring

/-- **The exclusion needs no aggregated rows.**  The separation inequality may be
stated with the two local term families only — the vertex terms and the
unordered pair terms — and it still excludes the rooted neighbourhood.  The
aggregated budget rows `P_S`, `P_T` and `M_T` of `theory/attachment-count.md` do
not occur. -/
theorem exclude_of_local_weighting {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v : Fin 25} (r : RootedSetup A v S T) (hTne : T.Nonempty)
    (wt : Fin 25 → Fin 25 → ℕ) (hloc : LocalWeights wt)
    (cert : ∀ m, allowed A S m →
      (∑ u ∈ S, (wt u u : ℤ) * termCap A S u u) +
        (∑ u ∈ S, ∑ w ∈ S.filter (fun w => u < w), (wt u w : ℤ) * termCap A S u w) <
      (T.card : ℤ) * ((∑ u ∈ S, (wt u u : ℤ) * termSat A m u u) +
        (∑ u ∈ S, ∑ w ∈ S.filter (fun w => u < w), (wt u w : ℤ) * termSat A m u w))) :
    False := by
  refine exclude_of_weighted_certificate h r hTne wt ?_
  intro m hall
  rw [budget_eq_local wt hloc, charge_eq_local wt hloc m]
  exact cert m hall

end LeapsInBounds.Proofs.BookRamseyLegalityRows
