/-
# Two obligations left for `R(B₃, B₁₀) ≤ 25`

`BookRamseyUpper25.upper_bound_3_10_25_of_certificates` takes three inputs.  This file
discharges the first of them (`maximum_degree_le_ten`) with the proof from
`BookRamseyDegreeTen`, so that the platform statement is reached from two fields
instead of three.

What is *not* claimed here: `max_nine_families` and `exclude_degree_ten` are still
hypotheses, spelled out as the two remaining fields of
`UpperBound25RemainingCertificates`.  That makes `upper_bound_3_10_25_of_remaining`
conditional on those two fields and on nothing else — in particular the degree
ceiling is no longer an assumption anywhere in the chain, and `#print axioms` on
`upper_bound_3_10_25_of_remaining` shows that the two fields appear as *hypotheses*
of the theorem, not as axioms.
-/

module

public import LeapsInBounds.Proofs.BookRamseyUpper25
public import LeapsInBounds.Proofs.BookRamseyDegreeTen
public import LeapsInBounds.Proofs.BookRamseyDegreeBounds

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyUpper25Assembly

open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyUpper25
open LeapsInBounds.Proofs.BookRamsey310Degree
open LeapsInBounds.Proofs.BookRamseyDegreeTen
open LeapsInBounds.Proofs.BookRamseyDegreeBounds

/-- The part of `UpperBound25Certificates` that is still open.  The first field of
that structure (`maximum_degree_le_ten`) is no longer a field anywhere: it is
`BookRamseyDegreeTen.maximum_degree_le_ten`. -/
structure UpperBound25RemainingCertificates : Prop where
  /-- Section 4 and Table 1: the four red edge counts nine-maximal graphs cannot have
  are excluded by the family certificates. -/
  max_nine_families : MaxNineFamilyCertificates
  /-- Sections 5 and 6: the degree-ten branch, including the six multiplicity
  intervals of the surviving `2P₁ + C₈` root profile. -/
  exclude_degree_ten :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → HasRedDegreeTen A → False

/-- Section 7 with the degree ceiling proved: the two remaining fields give
`R(B₃, B₁₀) ≤ 25`. -/
theorem upper_bound_3_10_25_of_remaining (c : UpperBound25RemainingCertificates) :
    UpperBound 3 10 25 :=
  upper_bound_3_10_25_of_certificates
    { maximum_degree_le_ten := maximum_degree_le_ten
      max_nine_families := c.max_nine_families
      exclude_degree_ten := c.exclude_degree_ten }

/-- The certificate record of `BookRamseyUpper25` rebuilt from the two remaining
fields, to show the substitution is definitionally what that record asks for. -/
theorem certificatesOfRemaining (c : UpperBound25RemainingCertificates) :
    UpperBound25Certificates where
  maximum_degree_le_ten := maximum_degree_le_ten
  max_nine_families := c.max_nine_families
  exclude_degree_ten := c.exclude_degree_ten

/-- The same statement through the explicit certificate record, as a consistency
check that both routes agree. -/
theorem upper_bound_3_10_25_of_remaining' (c : UpperBound25RemainingCertificates) :
    UpperBound 3 10 25 :=
  upper_bound_3_10_25_of_certificates (certificatesOfRemaining c)

/-- Unconditional minimum red degree seven, re-exported from
`BookRamseyDegreeBounds`. -/
theorem minimum_degree_ge_seven (A : Fin 25 → Fin 25 → ℤ) (h : Avoiding 2 9 A)
    (r : Fin 25) : 7 ≤ deg A r :=
  BookRamseyDegreeBounds.minimum_degree_ge_seven A h r

/-- Unconditional degree range `7 ≤ deg A r ≤ 10`, re-exported from
`BookRamseyDegreeBounds`. -/
theorem degree_bounds_seven_to_ten (A : Fin 25 → Fin 25 → ℤ) (h : Avoiding 2 9 A)
    (r : Fin 25) : 7 ≤ deg A r ∧ deg A r ≤ 10 :=
  BookRamseyDegreeBounds.degree_bounds_seven_to_ten A h r

/-- Unconditional maximum red degree classification `Δ ∈ {9, 10}`, re-exported
from `BookRamseyDegreeBounds`. -/
theorem max_degree_nine_or_ten (A : Fin 25 → Fin 25 → ℤ) (h : Avoiding 2 9 A) :
    MaximumRedDegreeNine A ∨ HasRedDegreeTen A :=
  BookRamseyDegreeBounds.max_degree_nine_or_ten A h

end LeapsInBounds.Proofs.BookRamseyUpper25Assembly
