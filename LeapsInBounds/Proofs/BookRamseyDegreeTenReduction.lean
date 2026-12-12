module

public import LeapsInBounds.Proofs.BookRamseyDegreeTenPaths
public import LeapsInBounds.Proofs.MaskCerts.D10All

@[expose] public section

/-!
# Reduction of degree ten to the six long-cycle profiles

The two path exclusions and the 98-profile certificate theorem use different
orders for the same eight residual profiles. Only membership inclusion is
needed, not equality of the ordered lists.
-/

namespace LeapsInBounds.Proofs.BookRamseyDegreeTenReduction

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyProfileTransport
open LeapsInBounds.Proofs.BookRamseyDegreeTenPaths
open LeapsInBounds.Proofs.MaskCerts

/-- Every residual profile in the certificate table occurs in the path/long-cycle
list. This is a finite, closed membership check, not a claim of list equality. -/
theorem openProfiles_subset :
    ∀ cs ∈ [csP10028, csP10045, csP10055, csP10069, csP10070, csP10071,
        csP10086, csP10105],
      cs ∈ profile5P2 :: profile3P2P4 :: sixLongCycleProfiles := by
  decide

/-- Every degree-10 vertex in a `(3, 10)`-avoiding 25-vertex colouring with
maximum degree at most 10 has red neighbourhood isomorphic to one of the six
long-cycle profiles. -/
theorem degree_ten_in_six_long_cycles_of_cap {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10) (r : Fin 25) (hr : deg A r = 10) :
    ∃ (cs : List Comp) (φ : Fin 25 → Fin 10),
      cs ∈ sixLongCycleProfiles ∧ ProfileLabeling A (redNeighbors A r) 10 cs φ := by
  refine degree_ten_in_six_long_cycles_of_certs h hmax ?_ r hr
  intro cs hcs hnot
  exact certTen_not_open cs hcs (fun hm => hnot (openProfiles_subset cs hm))

#print axioms openProfiles_subset
#print axioms degree_ten_in_six_long_cycles_of_cap

end LeapsInBounds.Proofs.BookRamseyDegreeTenReduction
