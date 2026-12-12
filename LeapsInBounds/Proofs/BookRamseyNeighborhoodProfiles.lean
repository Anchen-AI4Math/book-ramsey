module

public import LeapsInBounds.Proofs.BookRamseyDegreeTwelve

@[expose] public section

/-!
# Section 3.1: the neighbourhood counting row for every root degree

`BookRamseyDegreeTwelve` proves `Δ ≤ 12` by running the thirteen-neighbour
weighted incidence count with `S` of size thirteen and `T = univ \ insert v S`
of size eleven.  This module runs the *same* count for an arbitrary set `S` of
red neighbours of `v`, with `T = univ \ insert v S` of size `24 − S.card`, and
obtains the necessary inequality

```
T3 A S + 3 · Q2 A S + (S.card − 11) · S.card · (S.card − 1)
    − 20 · (24 − S.card)  ≤  (5 · S.card − 58) · E2 A S
```

(`neighborhood_constraint`).  Specialising to `S.card = 13` and using
`Q2 ≥ 3 · E2 − 26` and `T3 ≥ 0` recovers the contradiction of
`BookRamseyDegreeTwelve.maximum_degree_le_twelve`; specialising to
`S.card = 12` gives exactly the row `7e + 3i + 3t ≤ 90` that
`verification/check_profiles.py` calls the `hand` reason, because
`E2 = 2e`, `T3 = 6t` and `Q2 = 3 · E2 + 2i − 24` (`Q2_eq_of_profile_invariants`).

The three exclusion reasons of the degree-twelve certificate are separated here:

* `red_internal_over_page` / `blue_internal_over_page` — the `internal` reason:
  a pair of `S` already has more pages inside `S ∪ {v}` than its cap allows.
  These are direct consequences of the two page caps and need no enumeration.
* `neighborhood_constraint` — the `hand` reason: the weighted incidence count.
* `profile_excluded_of_weighted_row` — the `weighted` reason: an instantiation
  of `BookRamseyPaperCounts.excludes_attachment_profile`.  The separation
  inequality over the `2 ^ S.card` attachment masks is the only part that needs
  a certificate, and it is an explicit hypothesis of
  `WeightedProfileCertificate`, so the per-profile data can be swapped in when
  the certificate is available.
-/

namespace LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve

/-! ### Capacity of a pair of `S` with a free blue slack -/

/-- Capacity of the ordered pair `(u, w)` of `S` for pages outside
`S ∪ {v}`, when the blue slots already consumed inside `S` leave
`dH u + dH w − cH u w − k` slots and the red slots leave `1 − cH u w` slots.
For `S.card = d` the page caps give `k = d − 11`; keeping `k` as a parameter
lets the identity `capSumD_eq` be stated without a size hypothesis. -/
def spineCapD (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (k : ℤ) (u w : Fin 25) : ℤ :=
  2 * A u w * (1 - cH A S u w) + (1 - A u w) * (dH A S u + dH A S w - cH A S u w - k)

theorem spineCapD_diag {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (S : Finset (Fin 25)) (k : ℤ) (u : Fin 25) :
    spineCapD A S k u u = dH A S u - k := by
  have hc : cH A S u u = dH A S u := by
    unfold cH dH
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [h.symm x u, entry_sq h u x]
  unfold spineCapD
  rw [h.loopless u, hc]
  ring

/-! ### The four double sums that make up the capacity -/

theorem sum_cH_eq_Q2 {A : Fin 25 → Fin 25 → ℤ} (hs : ∀ i j, A i j = A j i)
    (S : Finset (Fin 25)) :
    (∑ u ∈ S, ∑ w ∈ S, cH A S u w) = Q2 A S := by
  unfold cH Q2
  have hswap : (∑ u ∈ S, ∑ w ∈ S, ∑ x ∈ S, A u x * A x w) =
      ∑ x ∈ S, ∑ u ∈ S, ∑ w ∈ S, A u x * A x w := by
    calc (∑ u ∈ S, ∑ w ∈ S, ∑ x ∈ S, A u x * A x w)
        = ∑ u ∈ S, ∑ x ∈ S, ∑ w ∈ S, A u x * A x w :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      _ = ∑ x ∈ S, ∑ u ∈ S, ∑ w ∈ S, A u x * A x w := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hmul : (∑ u ∈ S, ∑ w ∈ S, A u x * A x w) =
      (∑ u ∈ S, A u x) * (∑ w ∈ S, A x w) := by
    rw [Finset.sum_mul_sum]
  rw [hmul]
  have hx : (∑ u ∈ S, A u x) = dH A S x := Finset.sum_congr rfl (fun u _ => hs u x)
  have hx2 : (∑ w ∈ S, A x w) = dH A S x := rfl
  rw [hx, hx2]
  ring

theorem sum_aw_dH_left (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) :
    (∑ u ∈ S, ∑ w ∈ S, A u w * dH A S u) = Q2 A S := by
  unfold Q2
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.sum_mul]
  change dH A S u * dH A S u = (dH A S u) ^ 2
  ring

theorem sum_aw_dH_right {A : Fin 25 → Fin 25 → ℤ} (hs : ∀ i j, A i j = A j i)
    (S : Finset (Fin 25)) :
    (∑ u ∈ S, ∑ w ∈ S, A u w * dH A S w) = Q2 A S := by
  rw [Finset.sum_comm]
  unfold Q2
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← Finset.sum_mul]
  have hx : (∑ u ∈ S, A u w) = dH A S w := Finset.sum_congr rfl (fun u _ => hs u w)
  rw [hx]
  ring

theorem sum_aw_cH (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) :
    (∑ u ∈ S, ∑ w ∈ S, A u w * cH A S u w) = T3 A S := by
  unfold T3 cH
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ => ?_))
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by ring)

/-- The total capacity of all ordered pairs of `S`, diagonal included. -/
theorem capSumD_eq {A : Fin 25 → Fin 25 → ℤ} (hs : ∀ i j, A i j = A j i)
    (S : Finset (Fin 25)) (k : ℤ) :
    (∑ u ∈ S, ∑ w ∈ S, spineCapD A S k u w) =
      (2 * (S.card : ℤ) + k + 2) * E2 A S - T3 A S - 3 * Q2 A S - k * (S.card : ℤ) ^ 2 := by
  have hpw (u w : Fin 25) : spineCapD A S k u w =
      (2 + k) * A u w + dH A S u + dH A S w - cH A S u w - k -
        A u w * dH A S u - A u w * dH A S w - A u w * cH A S u w := by
    unfold spineCapD
    ring
  have S1 : (∑ u ∈ S, ∑ w ∈ S, (2 + k) * A u w) = (2 + k) * E2 A S := by
    unfold E2
    simp only [← Finset.mul_sum]
  have S2 : (∑ u ∈ S, ∑ _w ∈ S, dH A S u) = (S.card : ℤ) * E2 A S := by
    have hc : (∑ u ∈ S, ∑ _w ∈ S, dH A S u) = ∑ u ∈ S, (S.card : ℤ) * dH A S u := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hc, ← Finset.mul_sum]
    rfl
  have S3 : (∑ u ∈ S, ∑ w ∈ S, dH A S w) = (S.card : ℤ) * E2 A S := by
    have hc : (∑ u ∈ S, ∑ w ∈ S, dH A S w) = ∑ _u ∈ S, E2 A S :=
      Finset.sum_congr rfl (fun _ _ => rfl)
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have S4 : (∑ u ∈ S, ∑ w ∈ S, cH A S u w) = Q2 A S := sum_cH_eq_Q2 hs S
  have S5 : (∑ u ∈ S, ∑ _w ∈ S, k) = k * (S.card : ℤ) ^ 2 := by
    have hc : (∑ u ∈ S, ∑ _w ∈ S, k) = ∑ _u ∈ S, ((S.card : ℤ) * k) := by
      refine Finset.sum_congr rfl (fun _ _ => ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
    ring
  have S6 : (∑ u ∈ S, ∑ w ∈ S, A u w * dH A S u) = Q2 A S := sum_aw_dH_left A S
  have S7 : (∑ u ∈ S, ∑ w ∈ S, A u w * dH A S w) = Q2 A S := sum_aw_dH_right hs S
  have S8 : (∑ u ∈ S, ∑ w ∈ S, A u w * cH A S u w) = T3 A S := sum_aw_cH A S
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ => hpw u w))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [S1, S2, S3, S4, S5, S6, S7, S8]
  ring

/-! ### The page caps on a pair of `S`, for an arbitrary size of `S` -/

theorem red_cap_T_general {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v u w : Fin 25} (hu : u ∈ S) (hw : w ∈ S)
    (hS : ∀ x ∈ S, A v x = 1) (hvS : v ∉ S) (hvT : v ∉ T) (hdisj : Disjoint S T)
    (hcover : insert v (S ∪ T) = Finset.univ) (hr : A u w = 1) :
    (∑ z ∈ T, A z u * A z w) ≤ 1 - cH A S u w := by
  have hpart := sum_partition S T v hvS hvT hdisj hcover (fun x => A u x * A x w)
  have hcap := h.red_cap u w hr
  unfold common at hcap
  have hSsum : (∑ x ∈ S, A u x * A x w) = cH A S u w := rfl
  have hTsum : (∑ x ∈ T, A u x * A x w) = ∑ z ∈ T, A z u * A z w := by
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [h.symm z u]
  have hvterm : A u v * A v w = 1 := by
    rw [h.symm u v, hS u hu, hS w hw]
    ring
  rw [hSsum, hTsum, hvterm] at hpart
  omega

/-- The blue page cap on the pair `(u, w)` of `S`, for an arbitrary size of `S`:
the blue pages inside `S` number `S.card − 2 − dH u − dH w + cH u w`, so the
pages available in `T` are at most `dH u + dH w − cH u w − (S.card − 11)`. -/
theorem blue_cap_T_general {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v u w : Fin 25} (hu : u ∈ S) (hw : w ∈ S) (hne : u ≠ w)
    (hb : A u w = 0) (hS : ∀ x ∈ S, A v x = 1)
    (hvS : v ∉ S) (hvT : v ∉ T) (hdisj : Disjoint S T)
    (hcover : insert v (S ∪ T) = Finset.univ) :
    (∑ z ∈ T, (1 - A z u) * (1 - A z w)) ≤
      dH A S u + dH A S w - cH A S u w - ((S.card : ℤ) - 11) := by
  have hpart := sum_partition S T v hvS hvT hdisj hcover
    (fun x => blueAdj A u x * blueAdj A x w)
  have hcap := h.blue_cap u w hne hb
  unfold common at hcap
  have hvterm : blueAdj A u v * blueAdj A v w = 0 := by
    unfold blueAdj
    rw [if_neg (by intro he; exact hvS (he ▸ hu)), h.symm u v, hS u hu]
    ring
  have hSterm : (∑ x ∈ S, blueAdj A u x * blueAdj A x w) =
      (S.card : ℤ) - 2 - dH A S u - dH A S w + cH A S u w := by
    have hpw (x : Fin 25) (hx : x ∈ S) : blueAdj A u x * blueAdj A x w =
        (1 - A u x) * (1 - A x w) - (if x = u then (1 : ℤ) else 0) -
          (if x = w then (1 : ℤ) else 0) := by
      by_cases hxu : x = u
      · subst x
        simp [blueAdj, h.loopless u, hb, hne]
      · by_cases hxw : x = w
        · subst x
          simp [blueAdj, h.loopless w, hb, hne, Ne.symm hne]
        · simp only [blueAdj, if_neg hxu, if_neg hxw, if_neg (Ne.symm hxu)]
          ring
    have h1 : (∑ x ∈ S, blueAdj A u x * blueAdj A x w) =
        (∑ x ∈ S, (1 - A u x) * (1 - A x w)) - (∑ x ∈ S, if x = u then (1 : ℤ) else 0) -
          (∑ x ∈ S, if x = w then (1 : ℤ) else 0) := by
      rw [Finset.sum_congr rfl (fun x hx => hpw x hx)]
      simp only [Finset.sum_sub_distrib]
    rw [h1, Finset.sum_ite_eq' S u (fun _ => (1 : ℤ)), Finset.sum_ite_eq' S w (fun _ => (1 : ℤ)),
      if_pos hu, if_pos hw]
    have h2 : (∑ x ∈ S, (1 - A u x) * (1 - A x w)) =
        (S.card : ℤ) - dH A S u - dH A S w + cH A S u w := by
      have hp (x : Fin 25) : (1 - A u x) * (1 - A x w) = 1 - A u x - A x w + A u x * A x w := by
        ring
      rw [Finset.sum_congr rfl (fun x _ => hp x)]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hc1 : (∑ _x ∈ S, (1 : ℤ)) = (S.card : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc2 : (∑ x ∈ S, A u x) = dH A S u := rfl
      have hc3 : (∑ x ∈ S, A x w) = dH A S w := Finset.sum_congr rfl (fun x _ => h.symm x w)
      have hc4 : (∑ x ∈ S, A u x * A x w) = cH A S u w := rfl
      rw [hc1, hc2, hc3, hc4]
    rw [h2]
    ring
  have hTterm : (∑ z ∈ T, blueAdj A u z * blueAdj A z w) =
      ∑ z ∈ T, (1 - A z u) * (1 - A z w) := by
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have hzu : u ≠ z := fun he => Finset.disjoint_left.mp hdisj hu (he ▸ hz)
    have hzw : z ≠ w := fun he => Finset.disjoint_left.mp hdisj hw (he ▸ hz)
    unfold blueAdj
    rw [if_neg hzu, if_neg hzw, h.symm z u]
  rw [hvterm, hSterm, hTterm] at hpart
  omega

/-- Every off-diagonal pair of `S` contributes at most its capacity. -/
theorem contrib_sum_le_spineCapD {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v u w : Fin 25} (hu : u ∈ S) (hw : w ∈ S) (hne : u ≠ w)
    (hS : ∀ x ∈ S, A v x = 1)
    (hvS : v ∉ S) (hvT : v ∉ T) (hdisj : Disjoint S T)
    (hcover : insert v (S ∪ T) = Finset.univ) :
    (∑ z ∈ T, contrib A z u w) ≤ spineCapD A S ((S.card : ℤ) - 11) u w := by
  rcases h.binary u w with hb0 | hb1
  · have hsum : (∑ z ∈ T, contrib A z u w) = ∑ z ∈ T, (1 - A z u) * (1 - A z w) := by
      refine Finset.sum_congr rfl (fun z _ => ?_)
      unfold contrib
      rw [hb0]
      ring
    rw [hsum]
    have hb := blue_cap_T_general h hu hw hne hb0 hS hvS hvT hdisj hcover
    unfold spineCapD
    rw [hb0]
    omega
  · have hsum : (∑ z ∈ T, contrib A z u w) = 2 * ∑ z ∈ T, A z u * A z w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      unfold contrib
      rw [hb1]
      ring
    rw [hsum]
    have hr := red_cap_T_general h hu hw hS hvS hvT hdisj hcover hb1
    unfold spineCapD
    rw [hb1]
    omega

/-! ### The `internal` reason: a pair of `S` is already over its cap -/

/-- A red pair of `S` whose common red neighbours inside `S`, together with the
page `v`, already exceed the red page cap. -/
theorem red_internal_over_page {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S : Finset (Fin 25)} {v u w : Fin 25} (hu : u ∈ S) (hw : w ∈ S)
    (hS : ∀ x ∈ S, A v x = 1) (hr : A u w = 1) (hover : 2 < cH A S u w + 1) : False := by
  have hvS : v ∉ S := by
    intro hm
    have h0 := hS v hm
    rw [h.loopless v] at h0
    omega
  have hsub : (∑ x ∈ insert v S, A u x * A x w) ≤ ∑ x, A u x * A x w :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => mul_nonneg (entry_nonneg h u x) (entry_nonneg h x w))
  rw [Finset.sum_insert hvS] at hsub
  have h1 : A u v * A v w = 1 := by
    rw [h.symm u v, hS u hu, hS w hw]
    ring
  have hc : (∑ x ∈ S, A u x * A x w) = cH A S u w := rfl
  rw [h1, hc] at hsub
  have hcap := h.red_cap u w hr
  unfold common at hcap
  omega

/-- A blue pair of `S` whose common blue neighbours inside `S` already exceed
the blue page cap. -/
theorem blue_internal_over_page {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S : Finset (Fin 25)} {v u w : Fin 25} (hu : u ∈ S) (hw : w ∈ S) (hne : u ≠ w)
    (hS : ∀ x ∈ S, A v x = 1) (hb : A u w = 0)
    (hover : 9 < (S.card : ℤ) - 2 - dH A S u - dH A S w + cH A S u w) : False := by
  have hvS : v ∉ S := by
    intro hm
    have h0 := hS v hm
    rw [h.loopless v] at h0
    omega
  let T : Finset (Fin 25) := Finset.univ \ insert v S
  have hvT : v ∉ T := by simp [T]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and] at hxT
    exact hxT (Or.inr hxS)
  have hcover : insert v (S ∪ T) = Finset.univ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hx : x = v
    · exact Or.inl hx
    · by_cases hxS : x ∈ S
      · exact Or.inr (Or.inl hxS)
      · refine Or.inr (Or.inr ?_)
        simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and]
        simp [hx, hxS]
  have hb' := blue_cap_T_general h hu hw hne hb hS hvS hvT hdisj hcover
  have hnonneg : 0 ≤ ∑ z ∈ T, (1 - A z u) * (1 - A z w) :=
    Finset.sum_nonneg (fun z _ => mul_nonneg
      (by rcases h.binary z u with hz | hz <;> omega)
      (by rcases h.binary z w with hz | hz <;> omega))
  omega

/-! ### The neighbourhood counting row -/

/-- **Section 3.1, the counting row.**  For any set `S` of red neighbours of
`v`, with `T` the rest of the vertices, the weighted incidence count gives the
necessary inequality of the module docstring. -/
theorem neighborhood_constraint {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v : Fin 25}
    (hS : ∀ x ∈ S, A v x = 1) (hvS : v ∉ S) (hvT : v ∉ T) (hdisj : Disjoint S T)
    (hcover : insert v (S ∪ T) = Finset.univ) :
    T3 A S + 3 * Q2 A S + ((S.card : ℤ) - 11) * (S.card : ℤ) * ((S.card : ℤ) - 1) -
        20 * (24 - (S.card : ℤ)) ≤ (5 * (S.card : ℤ) - 58) * E2 A S := by
  have hTcard : (T.card : ℤ) = 24 - (S.card : ℤ) := by
    have hc : (insert v (S ∪ T)).card = 25 := by
      rw [hcover]
      simp [Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_insert_of_notMem (by simp [hvS, hvT]),
      Finset.card_union_of_disjoint hdisj] at hc
    omega
  -- Lower bound: the pages of `T` contribute at least `(24 − d)·(2·E2 − 20)`.
  have hlow : (24 - (S.card : ℤ)) * (2 * E2 A S - 20) + (∑ z ∈ T, bS A S z) ≤
      ∑ z ∈ T, ∑ u ∈ S, ∑ w ∈ S, contrib A z u w := by
    have hz (z : Fin 25) : 2 * E2 A S - 20 + bS A S z ≤ ∑ u ∈ S, ∑ w ∈ S, contrib A z u w :=
      pageSum_lower h hS z
    have hsum := Finset.sum_le_sum (s := T) (fun z _ => hz z)
    have hlhs : (∑ z ∈ T, (2 * E2 A S - 20 + bS A S z)) =
        (24 - (S.card : ℤ)) * (2 * E2 A S - 20) + ∑ z ∈ T, bS A S z := by
      rw [Finset.sum_add_distrib]
      have hc : (∑ _z ∈ T, (2 * E2 A S - 20)) = (T.card : ℤ) * (2 * E2 A S - 20) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hc, hTcard]
    rw [hlhs] at hsum
    exact hsum
  -- Upper bound: the off-diagonal capacity of the pairs of `S`.
  have hup : (∑ z ∈ T, ∑ u ∈ S, ∑ w ∈ S, contrib A z u w) ≤
      ((2 * (S.card : ℤ) + ((S.card : ℤ) - 11) + 1) * E2 A S - T3 A S - 3 * Q2 A S -
        ((S.card : ℤ) - 11) * (S.card : ℤ) * ((S.card : ℤ) - 1)) + (∑ z ∈ T, bS A S z) := by
    have hswap : (∑ z ∈ T, ∑ u ∈ S, ∑ w ∈ S, contrib A z u w) =
        ∑ u ∈ S, ∑ w ∈ S, ∑ z ∈ T, contrib A z u w := by
      calc (∑ z ∈ T, ∑ u ∈ S, ∑ w ∈ S, contrib A z u w)
          = ∑ z ∈ T, ∑ w ∈ S, ∑ u ∈ S, contrib A z u w :=
            Finset.sum_congr rfl (fun z _ => Finset.sum_comm)
        _ = ∑ w ∈ S, ∑ z ∈ T, ∑ u ∈ S, contrib A z u w := Finset.sum_comm
        _ = ∑ w ∈ S, ∑ u ∈ S, ∑ z ∈ T, contrib A z u w :=
            Finset.sum_congr rfl (fun w _ => Finset.sum_comm)
        _ = ∑ u ∈ S, ∑ w ∈ S, ∑ z ∈ T, contrib A z u w := Finset.sum_comm
    have hsplit (u : Fin 25) (hu : u ∈ S) : (∑ w ∈ S, ∑ z ∈ T, contrib A z u w) =
        (∑ w ∈ S.erase u, ∑ z ∈ T, contrib A z u w) + (∑ z ∈ T, contrib A z u u) :=
      (Finset.sum_erase_add S (fun w => ∑ z ∈ T, contrib A z u w) hu).symm
    have hoff (u : Fin 25) (hu : u ∈ S) :
        (∑ w ∈ S.erase u, ∑ z ∈ T, contrib A z u w) ≤
          ∑ w ∈ S.erase u, spineCapD A S ((S.card : ℤ) - 11) u w := by
      refine Finset.sum_le_sum (fun w hw => ?_)
      have hwS : w ∈ S := Finset.mem_of_mem_erase hw
      have hne : u ≠ w := (Finset.ne_of_mem_erase hw).symm
      exact contrib_sum_le_spineCapD h hu hwS hne hS hvS hvT hdisj hcover
    have hdiag (u : Fin 25) : (∑ z ∈ T, contrib A z u u) = ∑ z ∈ T, (1 - A z u) :=
      Finset.sum_congr rfl (fun z _ => contrib_diag h z u)
    have htot : (∑ u ∈ S, ∑ w ∈ S, ∑ z ∈ T, contrib A z u w) ≤
        (∑ u ∈ S, ∑ w ∈ S.erase u, spineCapD A S ((S.card : ℤ) - 11) u w) +
          (∑ z ∈ T, bS A S z) := by
      calc (∑ u ∈ S, ∑ w ∈ S, ∑ z ∈ T, contrib A z u w)
          = ∑ u ∈ S, ((∑ w ∈ S.erase u, ∑ z ∈ T, contrib A z u w) +
              (∑ z ∈ T, contrib A z u u)) :=
            Finset.sum_congr rfl (fun u hu => hsplit u hu)
        _ = (∑ u ∈ S, ∑ w ∈ S.erase u, ∑ z ∈ T, contrib A z u w) +
              (∑ u ∈ S, ∑ z ∈ T, (1 - A z u)) := by
            have hd : (∑ u ∈ S, ∑ z ∈ T, contrib A z u u) =
                ∑ u ∈ S, ∑ z ∈ T, (1 - A z u) :=
              Finset.sum_congr rfl (fun u _ => hdiag u)
            rw [Finset.sum_add_distrib, hd]
        _ ≤ (∑ u ∈ S, ∑ w ∈ S.erase u, spineCapD A S ((S.card : ℤ) - 11) u w) +
              (∑ u ∈ S, ∑ z ∈ T, (1 - A z u)) :=
            add_le_add (Finset.sum_le_sum (fun u hu => hoff u hu)) le_rfl
        _ = (∑ u ∈ S, ∑ w ∈ S.erase u, spineCapD A S ((S.card : ℤ) - 11) u w) +
              (∑ z ∈ T, bS A S z) := by
            rw [Finset.sum_comm]
            rfl
    have hcapdiag : (∑ u ∈ S, ∑ w ∈ S.erase u, spineCapD A S ((S.card : ℤ) - 11) u w) =
        (2 * (S.card : ℤ) + ((S.card : ℤ) - 11) + 1) * E2 A S - T3 A S - 3 * Q2 A S -
          ((S.card : ℤ) - 11) * (S.card : ℤ) * ((S.card : ℤ) - 1) := by
      have hd (u : Fin 25) (hu : u ∈ S) : (∑ w ∈ S, spineCapD A S ((S.card : ℤ) - 11) u w) =
          (∑ w ∈ S.erase u, spineCapD A S ((S.card : ℤ) - 11) u w) +
            spineCapD A S ((S.card : ℤ) - 11) u u :=
        (Finset.sum_erase_add S (fun w => spineCapD A S ((S.card : ℤ) - 11) u w) hu).symm
      have h1 : (∑ u ∈ S, ∑ w ∈ S.erase u, spineCapD A S ((S.card : ℤ) - 11) u w) =
          (∑ u ∈ S, ∑ w ∈ S, spineCapD A S ((S.card : ℤ) - 11) u w) -
            (∑ u ∈ S, spineCapD A S ((S.card : ℤ) - 11) u u) := by
        have h2 : (∑ u ∈ S, ∑ w ∈ S.erase u, spineCapD A S ((S.card : ℤ) - 11) u w) =
            ∑ u ∈ S, ((∑ w ∈ S, spineCapD A S ((S.card : ℤ) - 11) u w) -
              spineCapD A S ((S.card : ℤ) - 11) u u) := by
          refine Finset.sum_congr rfl (fun u hu => ?_)
          rw [hd u hu]
          ring
        rw [h2, Finset.sum_sub_distrib]
      have h3 : (∑ u ∈ S, spineCapD A S ((S.card : ℤ) - 11) u u) =
          E2 A S - ((S.card : ℤ) - 11) * (S.card : ℤ) := by
        have h4 : (∑ u ∈ S, spineCapD A S ((S.card : ℤ) - 11) u u) =
            ∑ u ∈ S, (dH A S u - ((S.card : ℤ) - 11)) :=
          Finset.sum_congr rfl (fun u _ => spineCapD_diag h S ((S.card : ℤ) - 11) u)
        rw [h4, Finset.sum_sub_distrib]
        have hc : (∑ u ∈ S, dH A S u) = E2 A S := rfl
        have hc2 : (∑ _u ∈ S, ((S.card : ℤ) - 11)) = ((S.card : ℤ) - 11) * (S.card : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hc, hc2]
      rw [h1, capSumD_eq h.symm S ((S.card : ℤ) - 11), h3]
      ring
    calc (∑ z ∈ T, ∑ u ∈ S, ∑ w ∈ S, contrib A z u w)
        = ∑ u ∈ S, ∑ w ∈ S, ∑ z ∈ T, contrib A z u w := hswap
      _ ≤ (∑ u ∈ S, ∑ w ∈ S.erase u, spineCapD A S ((S.card : ℤ) - 11) u w) +
            (∑ z ∈ T, bS A S z) := htot
      _ = ((2 * (S.card : ℤ) + ((S.card : ℤ) - 11) + 1) * E2 A S - T3 A S - 3 * Q2 A S -
            ((S.card : ℤ) - 11) * (S.card : ℤ) * ((S.card : ℤ) - 1)) +
            (∑ z ∈ T, bS A S z) := by
          rw [hcapdiag]
  have hcomb := le_trans hlow hup
  have hsub : (24 - (S.card : ℤ)) * (2 * E2 A S - 20) + (∑ z ∈ T, bS A S z) -
      ((2 * (S.card : ℤ) + ((S.card : ℤ) - 11) + 1) * E2 A S - T3 A S - 3 * Q2 A S -
        ((S.card : ℤ) - 11) * (S.card : ℤ) * ((S.card : ℤ) - 1) + (∑ z ∈ T, bS A S z)) ≤ 0 := by
    linarith
  have hid : (24 - (S.card : ℤ)) * (2 * E2 A S - 20) + (∑ z ∈ T, bS A S z) -
      ((2 * (S.card : ℤ) + ((S.card : ℤ) - 11) + 1) * E2 A S - T3 A S - 3 * Q2 A S -
        ((S.card : ℤ) - 11) * (S.card : ℤ) * ((S.card : ℤ) - 1) + (∑ z ∈ T, bS A S z)) =
    T3 A S + 3 * Q2 A S + ((S.card : ℤ) - 11) * (S.card : ℤ) * ((S.card : ℤ) - 1) -
      20 * (24 - (S.card : ℤ)) - (5 * (S.card : ℤ) - 58) * E2 A S := by ring
  rw [hid] at hsub
  linarith

/-- **Section 3.1, root degree twelve.**  The counting row at `S.card = 12`. -/
theorem degree_twelve_constraint {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v : Fin 25} (hcard : S.card = 12)
    (hS : ∀ x ∈ S, A v x = 1) (hvS : v ∉ S) (hvT : v ∉ T) (hdisj : Disjoint S T)
    (hcover : insert v (S ∪ T) = Finset.univ) :
    T3 A S + 3 * Q2 A S ≤ 2 * E2 A S + 108 := by
  have hrow := neighborhood_constraint h hS hvS hvT hdisj hcover
  have hcast : (S.card : ℤ) = 12 := by exact_mod_cast hcard
  rw [hcast] at hrow
  omega

/-! ### The `hand` reason: the row in terms of edges, triangles and isolates -/

/-- Number of isolated vertices of the red graph induced on `S`. -/
def isoCount (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) : ℤ :=
  ∑ u ∈ S, if dH A S u = 0 then 1 else 0

/-- Every red degree inside `S` is `0`, `1` or `2`. -/
theorem dH_trichotomy {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S : Finset (Fin 25)} {v u : Fin 25} (hu : u ∈ S) (hS : ∀ x ∈ S, A v x = 1) :
    dH A S u = 0 ∨ dH A S u = 1 ∨ dH A S u = 2 := by
  have h2 := dH_le_two h hu hS
  have h0 := dH_nonneg h S u
  omega

/-- **The profile invariant identity.**  Because the red graph on `S` has maximum
degree two, `dH u ^ 2 = 2 · dH u − [dH u = 1]` at every vertex, and the number of
degree-one vertices is `2 · |S| − 2 · i − E2`.  Hence
`Q2 = 3 · E2 + 2 · i − 2 · |S|`, where `i` counts the isolated vertices. -/
theorem Q2_eq {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) {S : Finset (Fin 25)}
    {v : Fin 25} (hS : ∀ x ∈ S, A v x = 1) :
    Q2 A S = 3 * E2 A S + 2 * isoCount A S - 2 * (S.card : ℤ) := by
  have hsq (u : Fin 25) (hu : u ∈ S) : (dH A S u) ^ 2 =
      2 * dH A S u - (if dH A S u = 1 then (1 : ℤ) else 0) := by
    rcases dH_trichotomy h hu hS with h' | h' | h' <;> simp [h']
  have hn1 (u : Fin 25) (hu : u ∈ S) : (if dH A S u = 1 then (1 : ℤ) else 0) =
      2 - 2 * (if dH A S u = 0 then 1 else 0) - dH A S u := by
    rcases dH_trichotomy h hu hS with h' | h' | h' <;> simp [h']
  have hQ : Q2 A S = 2 * E2 A S - ∑ u ∈ S, (if dH A S u = 1 then (1 : ℤ) else 0) := by
    unfold Q2
    rw [Finset.sum_congr rfl (fun u hu => hsq u hu), Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc : (∑ u ∈ S, dH A S u) = E2 A S := rfl
    rw [hc]
  have hn : (∑ u ∈ S, (if dH A S u = 1 then (1 : ℤ) else 0)) =
      2 * (S.card : ℤ) - 2 * isoCount A S - E2 A S := by
    unfold isoCount
    rw [Finset.sum_congr rfl (fun u hu => hn1 u hu)]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc1 : (∑ _u ∈ S, (2 : ℤ)) = 2 * (S.card : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    have hc2 : (∑ u ∈ S, dH A S u) = E2 A S := rfl
    rw [hc1, hc2]
  rw [hQ, hn]
  ring

/-- **The `hand` reason at root degree twelve**, in the invariants of the profile:
with `E2 = 2e`, `T3 = 6t` and `isoCount = i`, the counting row reads
`7e + 3t + 3i ≤ 90`, which is exactly the condition
`7e − 90 + 3i + 3t > 0` that `verification/check_profiles.py` calls `hand`. -/
theorem hand_constraint {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v : Fin 25} (hcard : S.card = 12)
    (hS : ∀ x ∈ S, A v x = 1) (hvS : v ∉ S) (hvT : v ∉ T) (hdisj : Disjoint S T)
    (hcover : insert v (S ∪ T) = Finset.univ) :
    7 * E2 A S + T3 A S + 6 * isoCount A S ≤ 180 := by
  have hrow := degree_twelve_constraint h hcard hS hvS hvT hdisj hcover
  rw [Q2_eq h hS] at hrow
  have hcast : (S.card : ℤ) = 12 := by exact_mod_cast hcard
  rw [hcast] at hrow
  linarith

/-! ### The two hand reasons as predicates -/

/-- The `hand` reason: the counting row of `neighborhood_constraint` is violated. -/
def HandExcluded (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) : Prop :=
  (5 * (S.card : ℤ) - 58) * E2 A S <
    T3 A S + 3 * Q2 A S + ((S.card : ℤ) - 11) * (S.card : ℤ) * ((S.card : ℤ) - 1) -
      20 * (24 - (S.card : ℤ))

theorem not_handExcluded {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v : Fin 25}
    (hS : ∀ x ∈ S, A v x = 1) (hvS : v ∉ S) (hvT : v ∉ T) (hdisj : Disjoint S T)
    (hcover : insert v (S ∪ T) = Finset.univ) : ¬ HandExcluded A S := by
  unfold HandExcluded
  exact not_lt_of_ge (neighborhood_constraint h hS hvS hvT hdisj hcover)

/-- The `internal` reason: some pair of `S` is already over its page cap inside
`S ∪ {v}`, before any vertex of `T` is attached. -/
def InternalExcluded (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) : Prop :=
  ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧
    ((A u w = 1 ∧ 2 < cH A S u w + 1) ∨
      (A u w = 0 ∧ 9 < (S.card : ℤ) - 2 - dH A S u - dH A S w + cH A S u w))

theorem not_internalExcluded {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S : Finset (Fin 25)} {v : Fin 25} (hS : ∀ x ∈ S, A v x = 1) :
    ¬ InternalExcluded A S := by
  rintro ⟨u, hu, w, hw, hne, ⟨hr, hover⟩ | ⟨hb, hover⟩⟩
  · exact red_internal_over_page h hu hw hS hr hover
  · exact blue_internal_over_page h hu hw hne hS hb hover

/-! ### The rooted-neighbourhood setup and the cardinality of `T` -/

/-- The setup of Sections 3.1 and 3.6: `S` is the whole red neighbourhood of the
root `v`, `T` its whole blue neighbourhood, and every vertex has red degree at
most `|S|` (the root attains the maximum red degree, or the ceiling of
`BookRamseyDegreeTwelve` is used at `|S| = 12`). -/
structure RootedSetup (A : Fin 25 → Fin 25 → ℤ) (v : Fin 25) (S T : Finset (Fin 25)) :
    Prop where
  red_in_S : ∀ x ∈ S, A v x = 1
  blue_in_T : ∀ z ∈ T, A v z = 0
  v_not_in_S : v ∉ S
  v_not_in_T : v ∉ T
  disjoint : Disjoint S T
  cover : insert v (S ∪ T) = Finset.univ
  degree_ceiling : ∀ u, deg A u ≤ (S.card : ℤ)

theorem card_T {S T : Finset (Fin 25)} {v : Fin 25} (hvS : v ∉ S) (hvT : v ∉ T)
    (hdisj : Disjoint S T) (hcover : insert v (S ∪ T) = Finset.univ) :
    (T.card : ℤ) = 24 - (S.card : ℤ) := by
  have hc : (insert v (S ∪ T)).card = 25 := by
    rw [hcover]
    simp [Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_insert_of_notMem (by simp [hvS, hvT]),
    Finset.card_union_of_disjoint hdisj] at hc
  omega

theorem deg_partition {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v u : Fin 25} (hvS : v ∉ S) (hvT : v ∉ T)
    (hdisj : Disjoint S T) (hcover : insert v (S ∪ T) = Finset.univ) :
    deg A u = A u v + dH A S u + ∑ z ∈ T, A z u := by
  have hpart := sum_partition S T v hvS hvT hdisj hcover (fun x => A u x)
  have hc1 : (∑ x ∈ S, A u x) = dH A S u := rfl
  have hc2 : (∑ x ∈ T, A u x) = ∑ z ∈ T, A z u :=
    Finset.sum_congr rfl (fun z _ => h.symm u z)
  unfold deg
  rw [hpart, hc1, hc2]

theorem blueAdj_nonneg {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) (i j : Fin 25) :
    0 ≤ blueAdj A i j := by
  unfold blueAdj
  split_ifs
  · omega
  · rcases h.binary i j with h0 | h1 <;> omega

end LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
