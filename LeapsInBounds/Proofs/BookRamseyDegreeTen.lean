/-
# G2 closed: the global maximum red degree is at most ten

`BookRamseyProfileCoverage.maximum_degree_le_ten_of_profile_certificates` asks for
exactly two inputs, one per degree:

* `cert12 : ∀ cs ∈ profiles 12, InternalExcludedCanon 12 cs ∨ HandExcludedCanon 12 cs
   ∨ CanonicalSeparating 12 cs 12`
* `cert11 : ∀ cs ∈ profiles 11, InternalExcludedCanon 11 cs ∨ HandExcludedCanon 11 cs
   ∨ CanonicalSeparating 11 cs 13`

`MaskCerts.certTwelve` and `MaskCerts.certEleven` have these statements verbatim and
take no further hypotheses: their disjunctions are discharged by kernel-checked
`decide` computation over the reflected bitmask enumeration plus the two computable
reason tests.  So this file adds no assumption; it only removes the `ProfileCoverage`
and per-profile certificate hypotheses from the degree reduction.

The degrees 10 and 9 are *not* used here, and their assemblers `certTen` / `certNine`
still carry an explicit `hopen` hypothesis for the profiles with no separating
weighting (8 profiles at degree 10, 17 at degree 9).  That is a separate gap and is
deliberately not touched by this file: the degree reduction to ten only needs 12 and 11.
-/

module

public import LeapsInBounds.Proofs.BookRamseyProfileCoverage
public import LeapsInBounds.Proofs.MaskCerts.D12All
public import LeapsInBounds.Proofs.MaskCerts.D11All

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyDegreeTen

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyProfileCoverage
open LeapsInBounds.Proofs.MaskCerts

/-- **G2.**  Every ordered graph on `Fin 25` avoiding a red book `B₃` and a blue
book `B₁₀` has red degree at most ten at every vertex.

In the encoding `Avoiding 2 9 A` the two page caps are `r = 2` and `b = 9`, i.e.
`common ≤ 2` on every red edge (no red `B₃`) and `common ≤ 9` on every blue pair
(no blue `B₁₀`); a book `B_k` has `k` common neighbours over its spine.

No hypothesis remains: the neighbourhood classification is
`BookRamseyProfileCoverage.profileCoverage`, and the per-profile certificates at
degrees 12 and 11 are `MaskCerts.certTwelve` and `MaskCerts.certEleven`. -/
theorem maximum_degree_le_ten :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≤ 10 :=
  maximum_degree_le_ten_of_profile_certificates certTwelve certEleven

/-- The same statement under a second name, so that downstream files can refer to
the degree ceiling either by the prose name or by the platform-facing one. -/
theorem maximum_degree_le_ten' :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≤ 10 :=
  maximum_degree_le_ten

end LeapsInBounds.Proofs.BookRamseyDegreeTen
