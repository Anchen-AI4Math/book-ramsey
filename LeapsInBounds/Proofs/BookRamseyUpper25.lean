module

public import LeapsInBounds.Proofs.BookRamseyMaxNine
public import LeapsInBounds.Proofs.BookRamsey310Degree
public import LeapsInBounds.Proofs.BookRamsey310Classification
public import LeapsInBounds.Proofs.BookRamseyDegreeTwelve
public import LeapsInBounds.Proofs.BookRamseyAttachmentCertificates
public import LeapsInBounds.Proofs.BookRamseyProfileTransport
public import LeapsInBounds.Proofs.BookRamseyLegalityRows

@[expose] public section

/-!
# Composition of the order-25 upper bound `R(B₃, B₁₀) ≤ 25`

This module is the integration layer of the preprint's Section 7.  It does not
add any axiom: every remaining obligation is an explicit hypothesis of a
`Prop`-valued structure, so `#print axioms` on the exported theorems reports
only the usual Lean/Mathlib axioms.

The proof of `LeapsInBounds.BookRamsey.UpperBound 3 10 25` is reduced to:

1. `maximum_degree_le_ten` — Section 3.1.  The thirteen-neighbour counting
   argument giving `Δ ≤ 12` is now a theorem of
   `LeapsInBounds.Proofs.BookRamseyDegreeTwelve.maximum_degree_le_twelve`; what
   remains of this stage are the rooted path/cycle profile certificates for root
   degrees twelve and eleven, collected in `DegreeStageProfileCertificates`.
2. the four family refutations of Section 4 / Table 1 (red edge counts 109,
   110, 111 and 112), which this file connects to the maximum-degree-nine
   branch through the already formalized `max_nine_edge_counts`.
3. `exclude_degree_ten` — Sections 5 and 6 (root profiles at degree ten, the
   anchor screens, the rooted SAT formulas and the six multiplicity intervals).

`min_degree_ge_three` is the first step of Section 3.2: a vertex of degree at
most eleven has a blue neighbour, and equation (1) on that blue spine forces
red degree at least three.
-/

namespace LeapsInBounds.Proofs.BookRamseyUpper25

open scoped BigOperators
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyPaperCounts
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamsey310Degree
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyAttachmentCertificates
open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyProfileTransport
open LeapsInBounds.Proofs.BookRamseyLegalityRows

/-- A red codegree is a sum of products of two entries of a `0`/`1` matrix. -/
theorem common_nonneg {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) (u v : Fin 25) :
    0 ≤ common A u v := by
  unfold common
  refine Finset.sum_nonneg (fun k _ => ?_)
  have h1 : 0 ≤ A u k := by rcases h.binary u k with hk | hk <;> omega
  have h2 : 0 ≤ A k v := by rcases h.binary k v with hk | hk <;> omega
  exact mul_nonneg h1 h2

/-- Section 3: the red graph induced on the red neighbourhood of a vertex has
maximum degree at most two.  Every red neighbour of `u` inside `N(v)` is a red
page of the spine `vu`, so this is the red page cap applied to that spine. -/
theorem red_neighborhood_degree_le_two {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (v u : Fin 25) (hvu : A v u = 1) :
    ((redNeighbors A u ∩ redNeighbors A v).card : ℤ) ≤ 2 := by
  have hset : redNeighbors A u ∩ redNeighbors A v = redCommon A v u := by
    ext w
    simp [redCommon, and_comm]
  rw [hset, card_redCommon h v u]
  exact h.red_cap v u hvu

/-- Section 3.2, first step.  Under the weak ceiling `Δ ≤ 11` every vertex has a
blue neighbour, and equation (1) on that blue spine gives `d(u) + d(v) ≥ 14`,
hence `δ ≥ 3`. -/
theorem min_degree_ge_three {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (hmax : ∀ i, deg A i ≤ 11) (v : Fin 25) : 3 ≤ deg A v := by
  have blue_neighbor : ∃ u, u ≠ v ∧ A u v = 0 := by
    by_contra! hall
    have all_red : ∀ u, u ≠ v → A u v = 1 := by
      intro u hne
      rcases h.binary u v with h0 | h1
      · exact absurd h0 (hall u hne)
      · exact h1
    have erase : redNeighbors A v = Finset.univ.erase v := by
      ext j
      simp only [mem_redNeighbors, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hj heq
        rw [heq, h.loopless v] at hj
        omega
      · intro hne
        exact (h.symm v j).trans (all_red j hne)
    have card : (redNeighbors A v).card = 24 := by
      rw [erase]
      have h1 : (Finset.univ.erase v).card = (Finset.univ : Finset (Fin 25)).card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_univ v)
      rw [h1, Finset.card_univ, Fintype.card_fin]
    have hdeg := card_redNeighbors h v
    rw [card] at hdeg
    have hv := hmax v
    omega
  obtain ⟨u, huv, hblue⟩ := blue_neighbor
  have hcap := blue_pair_capacity h u v huv hblue
  have hnn := common_nonneg h u v
  have hu := hmax u
  omega

/-- The four certified families of Section 4 and Table 1 of the preprint.  Each
field is the finite exclusion of one red edge count in the maximum-degree-nine
branch; the structural reduction to these four counts is
`BookRamseyMaxNine.max_nine_edge_counts`. -/
structure MaxNineFamilyCertificates : Prop where
  exclude_109 : ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → (∀ u, deg A u ≤ 9) →
    redEdgeCount A = 109 → False
  exclude_110 : ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → (∀ u, deg A u ≤ 9) →
    redEdgeCount A = 110 → False
  exclude_111 : ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → (∀ u, deg A u ≤ 9) →
    redEdgeCount A = 111 → False
  exclude_112 : ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → (∀ u, deg A u ≤ 9) →
    redEdgeCount A = 112 → False

/-- Section 4: the four family refutations exclude the maximum-degree-nine
branch. -/
theorem exclude_maximum_degree_nine_of_families (c : MaxNineFamilyCertificates)
    (A : Fin 25 → Fin 25 → ℤ) (h : Avoiding 2 9 A) (h9 : MaximumRedDegreeNine A) :
    False := by
  rcases max_nine_edge_counts h h9.1 with e | e | e | e
  · exact c.exclude_109 A h h9.1 e
  · exact c.exclude_110 A h h9.1 e
  · exact c.exclude_111 A h h9.1 e
  · exact c.exclude_112 A h h9.1 e

/-- The two steps of Section 3.1 that produce the degree ceiling, stated
separately so that the hand argument and the profile certificates can be
attacked independently. -/
structure DegreeStageCertificates : Prop where
  /-- Section 3.1: the thirteen-neighbour weighted incidence count. -/
  maximum_degree_le_twelve :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≤ 12
  /-- Section 3.1: the 232 rooted path/cycle profiles at root degree twelve. -/
  exclude_degree_twelve :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≠ 12
  /-- Section 3.1: the 156 rooted path/cycle profiles at root degree eleven. -/
  exclude_degree_eleven :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≠ 11

/-- What remains of Section 3.1 once the hand argument is formalized: the two
rooted path/cycle profile certificates at root degrees twelve and eleven. -/
structure DegreeStageProfileCertificates : Prop where
  /-- Section 3.1: the 232 rooted path/cycle profiles at root degree twelve. -/
  exclude_degree_twelve :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≠ 12
  /-- Section 3.1: the 156 rooted path/cycle profiles at root degree eleven. -/
  exclude_degree_eleven :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≠ 11

/-- Section 3.1: the proven thirteen-neighbour counting argument
`BookRamseyDegreeTwelve.maximum_degree_le_twelve` fills the first field of
`DegreeStageCertificates`; the two profile certificates fill the other two. -/
theorem degree_stage_certificates_of_hand_and_profiles
    (c : DegreeStageProfileCertificates) : DegreeStageCertificates where
  maximum_degree_le_twelve := maximum_degree_le_twelve
  exclude_degree_twelve := c.exclude_degree_twelve
  exclude_degree_eleven := c.exclude_degree_eleven

/-- Section 3.1: the two profile stages plus the hand argument give the degree
ceiling `Δ ≤ 10`. -/
theorem maximum_degree_le_ten_of_degree_stage (c : DegreeStageCertificates)
    (A : Fin 25 → Fin 25 → ℤ) (h : Avoiding 2 9 A) (i : Fin 25) : deg A i ≤ 10 := by
  have h12 := c.maximum_degree_le_twelve A h i
  have e12 := c.exclude_degree_twelve A h i
  have e11 := c.exclude_degree_eleven A h i
  omega

/-- Section 3.1: the hand argument plus the two profile stages give the degree
ceiling `Δ ≤ 10`, which is exactly the field
`UpperBound25Certificates.maximum_degree_le_ten`. -/
theorem maximum_degree_le_ten_of_hand_and_profiles
    (c : DegreeStageProfileCertificates) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≤ 10 :=
  maximum_degree_le_ten_of_degree_stage (degree_stage_certificates_of_hand_and_profiles c)

/-- Section 3.1: the two coverage hypotheses of
`BookRamseyAttachmentCertificates` — one per root degree — supply
`DegreeStageProfileCertificates`.  This is the precise shape of what the profile
certificates must still provide. -/
theorem degree_stage_profile_certificates_of_coverage
    (cov12 : ∀ (A : Fin 25 → Fin 25 → ℤ) (v : Fin 25) (S T : Finset (Fin 25)),
      Avoiding 2 9 A → RootedSetup A v S T → S.card = 12 →
      ¬ InternalExcluded A S → ¬ HandExcluded A S → HasSeparatingWeights A S T)
    (cov11 : ∀ (A : Fin 25 → Fin 25 → ℤ) (v : Fin 25) (S T : Finset (Fin 25)),
      Avoiding 2 9 A → RootedSetup A v S T → S.card = 11 →
      ¬ InternalExcluded A S → ¬ HandExcluded A S → HasSeparatingWeights A S T) :
    DegreeStageProfileCertificates where
  exclude_degree_twelve := exclude_degree_twelve_of_coverage cov12
  exclude_degree_eleven := fun A h => by
    have hmax := maximum_degree_le_twelve A h
    have h12 := exclude_degree_twelve_of_coverage cov12 A h
    exact exclude_degree_eleven_of_coverage cov11 A h (fun u => by
      have := hmax u
      have := h12 u
      omega)

/-- Section 3.1: the two coverage hypotheses give the degree ceiling `Δ ≤ 10`. -/
theorem maximum_degree_le_ten_of_coverage
    (cov12 : ∀ (A : Fin 25 → Fin 25 → ℤ) (v : Fin 25) (S T : Finset (Fin 25)),
      Avoiding 2 9 A → RootedSetup A v S T → S.card = 12 →
      ¬ InternalExcluded A S → ¬ HandExcluded A S → HasSeparatingWeights A S T)
    (cov11 : ∀ (A : Fin 25 → Fin 25 → ℤ) (v : Fin 25) (S T : Finset (Fin 25)),
      Avoiding 2 9 A → RootedSetup A v S T → S.card = 11 →
      ¬ InternalExcluded A S → ¬ HandExcluded A S → HasSeparatingWeights A S T) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≤ 10 :=
  maximum_degree_le_ten_of_hand_and_profiles
    (degree_stage_profile_certificates_of_coverage cov12 cov11)

/-- Section 3.1 with the canonical profile layer: the classification of a
maximum-degree-two neighbourhood by a canonical profile, together with one
certificate per canonical profile of `profiles 12` and `profiles 11`, supplies
`DegreeStageProfileCertificates`.  No hypothesis is stated about the actual red
adjacency matrix any more. -/
theorem degree_stage_profile_certificates_of_canonical_coverage
    (cls12 : ProfileCoverage 12)
    (cert12 : ∀ cs ∈ profiles 12,
      InternalExcludedCanon 12 cs ∨ HandExcludedCanon 12 cs ∨ CanonicalSeparating 12 cs 12)
    (cls11 : ProfileCoverage 11)
    (cert11 : ∀ cs ∈ profiles 11,
      InternalExcludedCanon 11 cs ∨ HandExcludedCanon 11 cs ∨ CanonicalSeparating 11 cs 13) :
    DegreeStageProfileCertificates where
  exclude_degree_twelve := exclude_degree_twelve_of_profile_coverage cls12 cert12
  exclude_degree_eleven := fun A h => by
    have hmax := maximum_degree_le_twelve A h
    have h12 := exclude_degree_twelve_of_profile_coverage cls12 cert12 A h
    exact exclude_degree_eleven_of_profile_coverage cls11 cert11 A h (fun u => by
      have := hmax u
      have := h12 u
      omega)

/-- Section 3.1: the classification and the canonical certificates give the
degree ceiling `Δ ≤ 10`. -/
theorem maximum_degree_le_ten_of_canonical_coverage
    (cls12 : ProfileCoverage 12)
    (cert12 : ∀ cs ∈ profiles 12,
      InternalExcludedCanon 12 cs ∨ HandExcludedCanon 12 cs ∨ CanonicalSeparating 12 cs 12)
    (cls11 : ProfileCoverage 11)
    (cert11 : ∀ cs ∈ profiles 11,
      InternalExcludedCanon 11 cs ∨ HandExcludedCanon 11 cs ∨ CanonicalSeparating 11 cs 13) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≤ 10 :=
  maximum_degree_le_ten_of_hand_and_profiles
    (degree_stage_profile_certificates_of_canonical_coverage cls12 cert12 cls11 cert11)

/-- The three outstanding inputs of the order-25 upper bound, stated at the
granularity of the preprint.  None of them is an axiom: each field is a
hypothesis of the composition theorems below. -/
structure UpperBound25Certificates : Prop where
  /-- Section 3.1: no vertex of red degree eleven or twelve.  Discharged by
  `maximum_degree_le_ten_of_hand_and_profiles` from the proven
  `BookRamseyDegreeTwelve.maximum_degree_le_twelve` and the two profile
  certificates. -/
  maximum_degree_le_ten :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≤ 10
  /-- Section 4 and Table 1: the four red edge counts are excluded. -/
  max_nine_families : MaxNineFamilyCertificates
  /-- Sections 5 and 6: the degree-ten branch, including the six multiplicity
  intervals of the surviving `2P₁ + C₈` root profile. -/
  exclude_degree_ten :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → HasRedDegreeTen A → False

/-- The three inputs assemble into the certificate interface of the degree
branch split. -/
theorem degree_branch_certificates_of_certificates (c : UpperBound25Certificates) :
    DegreeBranchCertificates where
  maximum_degree_le_ten := c.maximum_degree_le_ten
  exclude_maximum_degree_nine := exclude_maximum_degree_nine_of_families c.max_nine_families
  exclude_degree_ten := c.exclude_degree_ten

/-- Composition of Section 7: the three inputs give the platform statement
`R(B₃, B₁₀) ≤ 25`, starting from the platform definitions of
`LeapsInBounds.BookRamsey`. -/
theorem upper_bound_3_10_25_of_certificates (c : UpperBound25Certificates) :
    UpperBound 3 10 25 :=
  upper_bound_3_10_25_of_degree_branch_certificates
    (degree_branch_certificates_of_certificates c)

#print axioms common_nonneg
#print axioms red_neighborhood_degree_le_two
#print axioms min_degree_ge_three
#print axioms maximum_degree_le_twelve
#print axioms degree_stage_certificates_of_hand_and_profiles
#print axioms maximum_degree_le_ten_of_hand_and_profiles
#print axioms degree_stage_profile_certificates_of_coverage
#print axioms maximum_degree_le_ten_of_coverage
#print axioms degree_stage_profile_certificates_of_canonical_coverage
#print axioms maximum_degree_le_ten_of_canonical_coverage
#print axioms maximum_degree_le_ten_of_degree_stage
#print axioms exclude_maximum_degree_nine_of_families
#print axioms degree_branch_certificates_of_certificates
#print axioms upper_bound_3_10_25_of_certificates

end LeapsInBounds.Proofs.BookRamseyUpper25
