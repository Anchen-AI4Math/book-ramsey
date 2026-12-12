module

public import LeapsInBounds.Proofs.BookRamseyCanonicalProfiles

@[expose] public section

/-!
# Transport of the attachment certificate along a profile labeling

`BookRamseyAttachmentCertificates` leaves one hypothesis open: for every rooted
neighbourhood that survives the `internal` and `hand` reasons there is a
separating weighting (`HasSeparatingWeights A S T`), stated directly for the
*actual* red adjacency matrix `A` on the *actual* neighbourhood `S`.

This module removes the dependence on the actual labels.  A *profile labeling*
is a bijection `φ` from `S` onto `Fin d` that turns `A` restricted to `S` into
the canonical adjacency matrix `canonAdj d cs` of one of the canonical profiles
of `BookRamseyCanonicalProfiles`.  Along such a labeling

* `dH A S u = dcanon d cs (φ u)` and `cH A S u w = ccan d cs (φ u) (φ w)`,
* `termCap A S u w = termCapCanon d cs (φ u) (φ w)` and
  `termSat A m u w = termSatCanon d cs (m.image φ) (φ u) (φ w)`,
* `charge A S wt m = chargeCanon d cs wt' (m.image φ)` and
  `budget A S wt = budgetCanon d cs wt'` for the pulled-back weighting `wt'`,
* `allowed A S m` implies `allowedCanon d cs (m.image φ)`,
* `InternalExcluded A S ↔ InternalExcludedCanon d cs` and
  `HandExcluded A S ↔ HandExcludedCanon d cs`.

`hasSeparatingWeights_of_labeling` is the consequence: a separating weighting of
the *canonical* profile is a separating weighting of the actual neighbourhood.
`no_root_of_degree_of_profile_coverage` then states the degree-`d` exclusion with
two hypotheses only — the classification (`ProfileCoverage d`) and one
certificate per canonical profile of `profiles d`.

What is still open is `ProfileCoverage d`: the graph-theoretic statement that a
graph of maximum degree two on `d` vertices is isomorphic to one of the
`profiles d`.  `BookRamseyDegreeTwelve.dH_le_two` already supplies its
hypothesis, `∀ u ∈ S, dH A S u ≤ 2`.
-/

namespace LeapsInBounds.Proofs.BookRamseyProfileTransport

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyAttachmentCertificates
open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles

/-! ### Profile labelings -/

/-- A labeling of the red neighbourhood `S` by the canonical profile `cs`: `φ`
is a bijection from `S` onto `Fin d` that carries the red adjacency matrix of `S`
to `canonAdj d cs`. -/
structure ProfileLabeling (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (d : ℕ)
    (cs : List Comp) (φ : Fin 25 → Fin d) : Prop where
  card : S.card = d
  inj : ∀ u ∈ S, ∀ w ∈ S, φ u = φ w → u = w
  surj : ∀ y : Fin d, ∃ u ∈ S, φ u = y
  adj : ∀ u ∈ S, ∀ w ∈ S, A u w = canonAdj d cs (φ u) (φ w)

/-- **The classification statement.**  Every red neighbourhood of size `d` is
labeled by one of the canonical profiles of `profiles d`.  This is the one
graph-theoretic hypothesis that remains open; its hypothesis `∀ u ∈ S, dH A S u ≤
2` is `BookRamseyDegreeTwelve.dH_le_two`. -/
def ProfileCoverage (d : ℕ) : Prop :=
  ∀ (A : Fin 25 → Fin 25 → ℤ) (v : Fin 25) (S T : Finset (Fin 25)),
    Avoiding 2 9 A → RootedSetup A v S T → S.card = d →
    ∃ (cs : List Comp) (φ : Fin 25 → Fin d), cs ∈ profiles d ∧ ProfileLabeling A S d cs φ

/-! ### Reindexing sums along a labeling -/

theorem sum_labeling {d : ℕ} {S : Finset (Fin 25)} {φ : Fin 25 → Fin d}
    (hinj : ∀ u ∈ S, ∀ w ∈ S, φ u = φ w → u = w)
    (hsurj : ∀ y : Fin d, ∃ u ∈ S, φ u = y) (g : Fin d → ℤ) :
    (∑ u ∈ S, g (φ u)) = ∑ y : Fin d, g y := by
  refine Finset.sum_bij (fun u _ => φ u) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro u₁ hu₁ u₂ hu₂ h
    exact hinj u₁ hu₁ u₂ hu₂ h
  · intro y _
    obtain ⟨u, hu, rfl⟩ := hsurj y
    exact ⟨u, hu, rfl⟩
  · intro u _
    rfl

theorem sum2_labeling {d : ℕ} {S : Finset (Fin 25)} {φ : Fin 25 → Fin d}
    (hinj : ∀ u ∈ S, ∀ w ∈ S, φ u = φ w → u = w)
    (hsurj : ∀ y : Fin d, ∃ u ∈ S, φ u = y) (g : Fin d → Fin d → ℤ) :
    (∑ u ∈ S, ∑ w ∈ S, g (φ u) (φ w)) = ∑ i : Fin d, ∑ j : Fin d, g i j := by
  rw [Finset.sum_congr rfl (fun u _ => sum_labeling hinj hsurj (fun j => g (φ u) j))]
  exact sum_labeling hinj hsurj (fun i => ∑ j : Fin d, g i j)

theorem sum3_labeling {d : ℕ} {S : Finset (Fin 25)} {φ : Fin 25 → Fin d}
    (hinj : ∀ u ∈ S, ∀ w ∈ S, φ u = φ w → u = w)
    (hsurj : ∀ y : Fin d, ∃ u ∈ S, φ u = y) (g : Fin d → Fin d → Fin d → ℤ) :
    (∑ u ∈ S, ∑ w ∈ S, ∑ x ∈ S, g (φ u) (φ w) (φ x)) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, g i j k := by
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ =>
    sum_labeling hinj hsurj (fun k => g (φ u) (φ w) k)))]
  rw [Finset.sum_congr rfl (fun u _ =>
    sum_labeling hinj hsurj (fun j => ∑ k : Fin d, g (φ u) j k))]
  exact sum_labeling hinj hsurj (fun i => ∑ j : Fin d, ∑ k : Fin d, g i j k)

/-! ### The local invariants -/

theorem dH_eq {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {d : ℕ}
    {cs : List Comp} {φ : Fin 25 → Fin d} (L : ProfileLabeling A S d cs φ)
    {u : Fin 25} (hu : u ∈ S) : dH A S u = dcanon d cs (φ u) := by
  unfold dH dcanon
  rw [Finset.sum_congr rfl (fun w hw => L.adj u hu w hw)]
  exact sum_labeling L.inj L.surj (fun y => canonAdj d cs (φ u) y)

theorem cH_eq {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {d : ℕ}
    {cs : List Comp} {φ : Fin 25 → Fin d} (L : ProfileLabeling A S d cs φ)
    {u w : Fin 25} (hu : u ∈ S) (hw : w ∈ S) :
    cH A S u w = ccan d cs (φ u) (φ w) := by
  unfold cH ccan
  rw [Finset.sum_congr rfl (fun x hx => by rw [L.adj u hu x hx, L.adj x hx w hw])]
  exact sum_labeling L.inj L.surj (fun y => canonAdj d cs (φ u) y * canonAdj d cs y (φ w))

/-! ### The canonical global invariants -/

/-- Ordered red edges of the canonical profile. -/
def E2canon (d : ℕ) (cs : List Comp) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d, canonAdj d cs i j

/-- Ordered red triangles of the canonical profile. -/
def T3canon (d : ℕ) (cs : List Comp) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ x : Fin d,
    canonAdj d cs i j * canonAdj d cs i x * canonAdj d cs x j

/-- Sum of the squares of the red degrees of the canonical profile. -/
def Q2canon (d : ℕ) (cs : List Comp) : ℤ :=
  ∑ i : Fin d, (dcanon d cs i) ^ 2

theorem E2_eq {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {d : ℕ}
    {cs : List Comp} {φ : Fin 25 → Fin d} (L : ProfileLabeling A S d cs φ) :
    E2 A S = E2canon d cs := by
  unfold E2 E2canon
  rw [Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun w hw => L.adj u hu w hw))]
  exact sum2_labeling L.inj L.surj (fun i j => canonAdj d cs i j)

theorem Q2_eq {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {d : ℕ}
    {cs : List Comp} {φ : Fin 25 → Fin d} (L : ProfileLabeling A S d cs φ) :
    Q2 A S = Q2canon d cs := by
  unfold Q2 Q2canon
  rw [Finset.sum_congr rfl (fun u hu => by rw [dH_eq L hu])]
  exact sum_labeling L.inj L.surj (fun i => (dcanon d cs i) ^ 2)

theorem T3_eq {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {d : ℕ}
    {cs : List Comp} {φ : Fin 25 → Fin d} (L : ProfileLabeling A S d cs φ) :
    T3 A S = T3canon d cs := by
  unfold T3 T3canon
  rw [Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun w hw =>
    Finset.sum_congr rfl (fun x hx => by
      rw [L.adj u hu w hw, L.adj u hu x hx, L.adj x hx w hw])))]
  exact sum3_labeling L.inj L.surj
    (fun i j k => canonAdj d cs i j * canonAdj d cs i k * canonAdj d cs k j)

/-! ### The two hand reasons on a canonical profile -/

/-- The canonical `internal` reason. -/
def InternalExcludedCanon (d : ℕ) (cs : List Comp) : Prop :=
  ∃ i : Fin d, ∃ j : Fin d, i ≠ j ∧
    ((canonAdj d cs i j = 1 ∧ 2 < ccan d cs i j + 1) ∨
      (canonAdj d cs i j = 0 ∧
        9 < (d : ℤ) - 2 - dcanon d cs i - dcanon d cs j + ccan d cs i j))

/-- The canonical `hand` reason. -/
def HandExcludedCanon (d : ℕ) (cs : List Comp) : Prop :=
  (5 * (d : ℤ) - 58) * E2canon d cs <
    T3canon d cs + 3 * Q2canon d cs + ((d : ℤ) - 11) * (d : ℤ) * ((d : ℤ) - 1) -
      20 * (24 - (d : ℤ))

theorem internalExcluded_iff {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {d : ℕ}
    {cs : List Comp} {φ : Fin 25 → Fin d} (L : ProfileLabeling A S d cs φ) :
    InternalExcluded A S ↔ InternalExcludedCanon d cs := by
  have hd : (S.card : ℤ) = (d : ℤ) := by exact_mod_cast L.card
  constructor
  · rintro ⟨u, hu, w, hw, hne, h⟩
    refine ⟨φ u, φ w, fun he => hne (L.inj u hu w hw he), ?_⟩
    rcases h with ⟨hr, hover⟩ | ⟨hb, hover⟩
    · refine Or.inl ⟨L.adj u hu w hw ▸ hr, ?_⟩
      rw [← cH_eq L hu hw]
      exact hover
    · refine Or.inr ⟨L.adj u hu w hw ▸ hb, ?_⟩
      rw [← dH_eq L hu, ← dH_eq L hw, ← cH_eq L hu hw, ← hd]
      exact hover
  · rintro ⟨i, j, hij, h⟩
    obtain ⟨u, hu, rfl⟩ := L.surj i
    obtain ⟨w, hw, rfl⟩ := L.surj j
    have hne : u ≠ w := fun he => hij (congrArg φ he)
    refine ⟨u, hu, w, hw, hne, ?_⟩
    rcases h with ⟨hr, hover⟩ | ⟨hb, hover⟩
    · refine Or.inl ⟨(L.adj u hu w hw).symm ▸ hr, ?_⟩
      rw [cH_eq L hu hw]
      exact hover
    · refine Or.inr ⟨(L.adj u hu w hw).symm ▸ hb, ?_⟩
      rw [dH_eq L hu, dH_eq L hw, cH_eq L hu hw, hd]
      exact hover

theorem handExcluded_iff {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {d : ℕ}
    {cs : List Comp} {φ : Fin 25 → Fin d} (L : ProfileLabeling A S d cs φ) :
    HandExcluded A S ↔ HandExcludedCanon d cs := by
  have hd : (S.card : ℤ) = (d : ℤ) := by exact_mod_cast L.card
  unfold HandExcluded HandExcludedCanon
  rw [E2_eq L, Q2_eq L, T3_eq L, hd]

/-! ### The terms -/

theorem termCap_eq {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {d : ℕ}
    {cs : List Comp} {φ : Fin 25 → Fin d} (L : ProfileLabeling A S d cs φ)
    {u w : Fin 25} (hu : u ∈ S) (hw : w ∈ S) :
    termCap A S u w = termCapCanon d cs (φ u) (φ w) := by
  unfold termCap termCapCanon
  have hd : (S.card : ℤ) = (d : ℤ) := by exact_mod_cast L.card
  by_cases h : u = w
  · subst w
    rw [if_pos rfl, if_pos rfl]
    rw [hd, dH_eq L hu]
  · have h' : φ u ≠ φ w := fun he => h (L.inj u hu w hw he)
    rw [if_neg h, if_neg h']
    have hadj : A u w = canonAdj d cs (φ u) (φ w) := L.adj u hu w hw
    by_cases hc : canonAdj d cs (φ u) (φ w) = 1
    · rw [if_pos (hadj.trans hc), if_pos hc, cH_eq L hu hw]
    · rw [if_neg (fun h1 => hc (hadj.symm.trans h1)), if_neg hc, hd,
        dH_eq L hu, dH_eq L hw, cH_eq L hu hw]

theorem mem_image_iff {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {d : ℕ}
    {cs : List Comp} {φ : Fin 25 → Fin d} (L : ProfileLabeling A S d cs φ)
    (m : Finset (Fin 25)) (hm : m ⊆ S) {x : Fin 25} (hx : x ∈ S) :
    x ∈ m ↔ φ x ∈ Finset.image φ m := by
  constructor
  · intro hx'
    exact Finset.mem_image.mpr ⟨x, hx', rfl⟩
  · intro h
    obtain ⟨y, hy, hyφ⟩ := Finset.mem_image.mp h
    rwa [L.inj y (hm hy) x hx hyφ] at hy

theorem termSat_eq {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {d : ℕ}
    {cs : List Comp} {φ : Fin 25 → Fin d} (L : ProfileLabeling A S d cs φ)
    (m : Finset (Fin 25)) (hm : m ⊆ S) {u w : Fin 25} (hu : u ∈ S) (hw : w ∈ S) :
    termSat A m u w = termSatCanon d cs (Finset.image φ m) (φ u) (φ w) := by
  unfold termSat termSatCanon
  by_cases h : u = w
  · subst w
    rw [if_pos rfl, if_pos rfl]
    by_cases hu' : u ∈ m
    · rw [if_pos hu', if_pos ((mem_image_iff L m hm hu).mp hu')]
    · rw [if_neg hu', if_neg (fun h' => hu' ((mem_image_iff L m hm hu).mpr h'))]
  · have h' : φ u ≠ φ w := fun he => h (L.inj u hu w hw he)
    rw [if_neg h, if_neg h']
    have hadj : A u w = canonAdj d cs (φ u) (φ w) := L.adj u hu w hw
    by_cases hc : canonAdj d cs (φ u) (φ w) = 1
    · rw [if_pos (hadj.trans hc), if_pos hc]
      by_cases h1 : u ∈ m ∧ w ∈ m
      · rw [if_pos h1, if_pos ⟨(mem_image_iff L m hm hu).mp h1.1,
          (mem_image_iff L m hm hw).mp h1.2⟩]
      · rw [if_neg h1, if_neg (fun h2 => h1 ⟨(mem_image_iff L m hm hu).mpr h2.1,
          (mem_image_iff L m hm hw).mpr h2.2⟩)]
    · rw [if_neg (fun h1 => hc (hadj.symm.trans h1)), if_neg hc]
      by_cases h1 : u ∉ m ∧ w ∉ m
      · rw [if_pos h1, if_pos ⟨fun h2 => h1.1 ((mem_image_iff L m hm hu).mpr h2),
          fun h2 => h1.2 ((mem_image_iff L m hm hw).mpr h2)⟩]
      · rw [if_neg h1, if_neg (fun ⟨h2u, h2w⟩ => h1
          ⟨fun h3 => h2u ((mem_image_iff L m hm hu).mp h3),
           fun h3 => h2w ((mem_image_iff L m hm hw).mp h3)⟩)]

/-! ### The weighted sums -/

/-- The weighting of the actual terms pulled back from a canonical weighting. -/
def pullWeights {d : ℕ} (S : Finset (Fin 25)) (φ : Fin 25 → Fin d)
    (wt : Fin d → Fin d → ℕ) : Fin 25 → Fin 25 → ℕ :=
  fun u w => if u ∈ S ∧ w ∈ S then wt (φ u) (φ w) else 0

theorem charge_eq {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {d : ℕ}
    {cs : List Comp} {φ : Fin 25 → Fin d} (L : ProfileLabeling A S d cs φ)
    (wt : Fin d → Fin d → ℕ) (m : Finset (Fin 25)) (hm : m ⊆ S) :
    charge A S (pullWeights S φ wt) m = chargeCanon d cs wt (Finset.image φ m) := by
  unfold charge chargeCanon
  have hcongr : (∑ u ∈ S, ∑ w ∈ S, (pullWeights S φ wt u w : ℤ) * termSat A m u w) =
      ∑ u ∈ S, ∑ w ∈ S,
        (wt (φ u) (φ w) : ℤ) * termSatCanon d cs (Finset.image φ m) (φ u) (φ w) := by
    refine Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun w hw => ?_))
    have hwt : pullWeights S φ wt u w = wt (φ u) (φ w) := by
      unfold pullWeights
      rw [if_pos ⟨hu, hw⟩]
    rw [hwt, termSat_eq L m hm hu hw]
  rw [hcongr]
  exact sum2_labeling L.inj L.surj
    (fun i j => (wt i j : ℤ) * termSatCanon d cs (Finset.image φ m) i j)

theorem budget_eq {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {d : ℕ}
    {cs : List Comp} {φ : Fin 25 → Fin d} (L : ProfileLabeling A S d cs φ)
    (wt : Fin d → Fin d → ℕ) :
    budget A S (pullWeights S φ wt) = budgetCanon d cs wt := by
  unfold budget budgetCanon
  have hcongr : (∑ u ∈ S, ∑ w ∈ S, (pullWeights S φ wt u w : ℤ) * termCap A S u w) =
      ∑ u ∈ S, ∑ w ∈ S, (wt (φ u) (φ w) : ℤ) * termCapCanon d cs (φ u) (φ w) := by
    refine Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun w hw => ?_))
    have hwt : pullWeights S φ wt u w = wt (φ u) (φ w) := by
      unfold pullWeights
      rw [if_pos ⟨hu, hw⟩]
    rw [hwt, termCap_eq L hu hw]
  rw [hcongr]
  exact sum2_labeling L.inj L.surj (fun i j => (wt i j : ℤ) * termCapCanon d cs i j)

/-! ### Admissibility -/

theorem allowed_of_labeling {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {d : ℕ}
    {cs : List Comp} {φ : Fin 25 → Fin d} (L : ProfileLabeling A S d cs φ)
    (m : Finset (Fin 25)) (hm : m ⊆ S) (hall : allowed A S m) :
    allowedCanon d cs (Finset.image φ m) := by
  obtain ⟨_, hcard_cond, hblue, hzero⟩ := hall
  refine ⟨?_, ?_, ?_⟩
  · have hinj' : Set.InjOn φ (↑m : Set (Fin 25)) :=
      fun x hx y hy h => L.inj x (hm hx) y (hm hy) h
    have hcard : (Finset.image φ m).card = m.card := Finset.card_image_of_injOn hinj'
    have hd : (S.card : ℤ) = (d : ℤ) := by exact_mod_cast L.card
    rw [hd] at hcard_cond
    rw [hcard]
    exact hcard_cond
  · intro i hi
    obtain ⟨u, hu, rfl⟩ := L.surj i
    have hum : u ∉ m := by
      intro h
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨u, h, rfl⟩)
    have hb := hblue u (Finset.mem_sdiff.mpr ⟨hu, hum⟩)
    have hcard_eq : (((S \ m).erase u).filter (fun w => A u w = 0)).card =
        (((Finset.univ \ Finset.image φ m).erase (φ u)).filter
          (fun j => canonAdj d cs (φ u) j = 0)).card := by
      refine Finset.card_bij (fun w _ => φ w) ?_ ?_ ?_
      · intro w hw
        obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
        have hwS : w ∈ S := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hw1)).1
        have hwm : w ∉ m := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hw1)).2
        have hwu : w ≠ u := Finset.ne_of_mem_erase hw1
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨fun he => hwu (L.inj w hwS u hu he), ?_⟩
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hwm ?_⟩
          obtain ⟨y, hy, hyφ⟩ := Finset.mem_image.mp h
          rwa [L.inj y (hm hy) w hwS hyφ] at hy
        · rw [← L.adj u hu w hwS]
          exact hw2
      · intro w₁ hw₁ w₂ hw₂ he
        exact L.inj w₁
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hw₁).1)).1
          w₂
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hw₂).1)).1 he
      · intro j hj
        obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
        have hju : j ≠ φ u := Finset.ne_of_mem_erase hj1
        obtain ⟨w, hw, rfl⟩ := L.surj j
        have hwm : w ∉ m := by
          intro h
          exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj1)).2
            (Finset.mem_image.mpr ⟨w, h, rfl⟩)
        have hwu : w ≠ u := fun he => hju (congrArg φ he)
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu,
          Finset.mem_sdiff.mpr ⟨hw, hwm⟩⟩, ?_⟩, rfl⟩
        rw [L.adj u hu w hw]
        exact hj2
    rw [← hcard_eq]
    exact hb
  · intro i j hij hcap
    obtain ⟨u, hu, rfl⟩ := L.surj i
    obtain ⟨w, hw, rfl⟩ := L.surj j
    have huw : u ≠ w := fun he => hij (congrArg φ he)
    have hcap' : termCap A S u w ≤ 0 := by
      rw [termCap_eq L hu hw]
      exact hcap
    have hz := hzero u hu w hw huw hcap'
    rw [← termSat_eq L m hm hu hw]
    exact hz

/-! ### The separating weighting is transported -/

/-- **The transported certificate.**  A separating weighting of the canonical
profile is a separating weighting of the actual rooted neighbourhood. -/
theorem hasSeparatingWeights_of_labeling {A : Fin 25 → Fin 25 → ℤ}
    {S T : Finset (Fin 25)} {d : ℕ} {cs : List Comp} {φ : Fin 25 → Fin d}
    (L : ProfileLabeling A S d cs φ) (hcert : CanonicalSeparating d cs T.card) :
    HasSeparatingWeights A S T := by
  obtain ⟨wt, hwt⟩ := hcert
  refine ⟨pullWeights S φ wt, ?_⟩
  intro m hall
  have hm : m ⊆ S := hall.1
  rw [budget_eq L wt, charge_eq L wt m hm]
  exact hwt (Finset.image φ m) (allowed_of_labeling L m hm hall)

/-! ### The degree-`d` exclusion from the classification and the certificates -/

/-- **The coverage interface with canonical certificates.**  If every red
neighbourhood of size `d` is labeled by one of the canonical profiles of
`profiles d`, and every canonical profile carries either one of the two hand
reasons or a separating weighting, then no vertex has red degree `d`. -/
theorem no_root_of_degree_of_profile_coverage {d : ℕ} (hd : d ≤ 23)
    (cls : ProfileCoverage d)
    (cert : ∀ cs ∈ profiles d,
      InternalExcludedCanon d cs ∨ HandExcludedCanon d cs ∨ CanonicalSeparating d cs (24 - d)) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → (∀ u, deg A u ≤ (d : ℤ)) → ∀ i, deg A i ≠ d := by
  intro A h hdeg i hdegi
  let S : Finset (Fin 25) := redNeighbors A i
  let T : Finset (Fin 25) := Finset.univ \ insert i S
  have hScard : S.card = d := by
    have hc := card_redNeighbors h i
    have h1 : ((redNeighbors A i).card : ℤ) = (d : ℤ) := by omega
    exact_mod_cast h1
  have hiS : i ∉ S := by
    intro hm
    have h0 := mem_redNeighbors.mp hm
    rw [h.loopless i] at h0
    omega
  have r : RootedSetup A i S T := by
    refine ⟨?_, ?_, hiS, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact mem_redNeighbors.mp hx
    · intro z hz
      simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and] at hz
      have hzS : z ∉ S := fun hm => hz (Or.inr hm)
      rcases h.binary i z with h0 | h1
      · exact h0
      · exact absurd (mem_redNeighbors.mpr h1) hzS
    · simp [T]
    · rw [Finset.disjoint_left]
      intro x hxS hxT
      simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and] at hxT
      exact hxT (Or.inr hxS)
    · ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hx : x = i
      · exact Or.inl hx
      · by_cases hxS : x ∈ S
        · exact Or.inr (Or.inl hxS)
        · refine Or.inr (Or.inr ?_)
          simp [T, hx, hxS]
    · intro u
      have h2 : (S.card : ℤ) = (d : ℤ) := by exact_mod_cast hScard
      rw [h2]
      exact hdeg u
  obtain ⟨cs, φ, hcs, L⟩ := cls A i S T h r hScard
  have hTcard : T.card = 24 - d := by
    have h1 := card_T r.v_not_in_S r.v_not_in_T r.disjoint r.cover
    have h2 : (S.card : ℤ) = (d : ℤ) := by exact_mod_cast hScard
    omega
  rcases cert cs hcs with hint | hhand | hsep
  · exact not_internalExcluded h r.red_in_S ((internalExcluded_iff L).mpr hint)
  · exact not_handExcluded h r.red_in_S r.v_not_in_S r.v_not_in_T r.disjoint r.cover
      ((handExcluded_iff L).mpr hhand)
  · have hTne : T.Nonempty := by
      have h1 := card_T r.v_not_in_S r.v_not_in_T r.disjoint r.cover
      have h2 : (S.card : ℤ) = (d : ℤ) := by exact_mod_cast hScard
      rw [h2] at h1
      exact Finset.card_pos.mp (by omega)
    obtain ⟨wt, hwt⟩ := hasSeparatingWeights_of_labeling L (hTcard ▸ hsep)
    exact exclude_of_weighted_certificate h r hTne wt hwt

/-- Root degree twelve from the classification and the canonical certificates. -/
theorem exclude_degree_twelve_of_profile_coverage
    (cls : ProfileCoverage 12)
    (cert : ∀ cs ∈ profiles 12,
      InternalExcludedCanon 12 cs ∨ HandExcludedCanon 12 cs ∨ CanonicalSeparating 12 cs 12) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≠ 12 := by
  intro A h
  have h12 : ∀ u, deg A u ≤ (12 : ℤ) := fun u => by
    have := maximum_degree_le_twelve A h u
    omega
  exact no_root_of_degree_of_profile_coverage (by decide) cls cert A h h12

/-- Root degree eleven from the classification and the canonical certificates. -/
theorem exclude_degree_eleven_of_profile_coverage
    (cls : ProfileCoverage 11)
    (cert : ∀ cs ∈ profiles 11,
      InternalExcludedCanon 11 cs ∨ HandExcludedCanon 11 cs ∨ CanonicalSeparating 11 cs 13) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → (∀ u, deg A u ≤ 11) → ∀ i, deg A i ≠ 11 := by
  intro A h h11
  have h11' : ∀ u, deg A u ≤ (11 : ℤ) := fun u => by
    have := h11 u
    omega
  exact no_root_of_degree_of_profile_coverage (by decide) cls cert A h h11'

/-- **Section 3.1 with canonical certificates.**  The degree ceiling `Δ ≤ 10`
follows from the classification `ProfileCoverage` at the two root degrees twelve
and eleven, together with one certificate per canonical profile.  No hypothesis
is stated about the actual red adjacency matrix any more. -/
theorem maximum_degree_le_ten_of_profile_coverage
    (cls12 : ProfileCoverage 12)
    (cert12 : ∀ cs ∈ profiles 12,
      InternalExcludedCanon 12 cs ∨ HandExcludedCanon 12 cs ∨ CanonicalSeparating 12 cs 12)
    (cls11 : ProfileCoverage 11)
    (cert11 : ∀ cs ∈ profiles 11,
      InternalExcludedCanon 11 cs ∨ HandExcludedCanon 11 cs ∨ CanonicalSeparating 11 cs 13) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≤ 10 := by
  intro A h i
  have hmax := maximum_degree_le_twelve A h
  have h12 := exclude_degree_twelve_of_profile_coverage cls12 cert12 A h
  have h11 := exclude_degree_eleven_of_profile_coverage cls11 cert11 A h (fun u => by
    have := hmax u
    have := h12 u
    omega)
  have := hmax i
  have := h12 i
  have := h11 i
  omega

end LeapsInBounds.Proofs.BookRamseyProfileTransport
