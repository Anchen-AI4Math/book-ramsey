module

public import LeapsInBounds.Proofs.BookRamseyDegreeTen
public import LeapsInBounds.Proofs.BookRamseyDegreeTenReduction
public import LeapsInBounds.Proofs.BookRamseyDegreeTenCover
public import LeapsInBounds.Proofs.BookRamsey310Degree
public import LeapsInBounds.Proofs.BookRamseyUpper25Assembly

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyDegreeTenFinish

open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamsey310Degree
open LeapsInBounds.Proofs.BookRamseyUpper25

/-- Unconditional exclusion of red degree 10 on 25 vertices avoiding `B₃` and `B₁₀`. -/
theorem exclude_degree_ten :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → HasRedDegreeTen A → False := by
  intro A h ⟨r, hr⟩
  have hmax := BookRamseyDegreeTen.maximum_degree_le_ten A h
  obtain ⟨cs, φ, hcs, hL⟩ :=
    BookRamseyDegreeTenReduction.degree_ten_in_six_long_cycles_of_cap h hmax r hr
  exact BookRamseyDegreeTenCover.exclude_six_long_cycles h hmax hr hcs hL

/-- Only the maximum-degree-nine family certificates remain for the platform
upper bound. This theorem deliberately retains that explicit hypothesis. -/
theorem upper_bound_3_10_25_of_max_nine (c : MaxNineFamilyCertificates) :
    UpperBound 3 10 25 :=
  BookRamseyUpper25Assembly.upper_bound_3_10_25_of_remaining
    { max_nine_families := c, exclude_degree_ten := exclude_degree_ten }

#print axioms exclude_degree_ten
#print axioms upper_bound_3_10_25_of_max_nine

end LeapsInBounds.Proofs.BookRamseyDegreeTenFinish
