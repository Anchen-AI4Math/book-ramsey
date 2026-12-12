module

public import LeapsInBounds.Proofs.BookRamseyLowDeficit112

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyOneLow112

open scoped BigOperators
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyPaperCounts
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyProfileTransport
open LeapsInBounds.Proofs.BookRamseyProfileCoverage
open LeapsInBounds.Proofs.WeightedEdgeCover
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycles
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mask8_pair_row_identity :
    ((List.range 256).all fun m =>
      if bitCount 8 m == 3 then
        (List.finRange 8).all fun i =>
          ((List.finRange 28).map fun k =>
            let p := pairs8.getD k.val (0, 0)
            if (p.1 == i.val || p.2 == i.val) && (m.testBit p.1 && m.testBit p.2) then 1 else 0).sum ==
          (if m.testBit i.val then 2 else 0)
      else true) = true := by
  decide +kernel

theorem w4Masks_bitCount4 (wMask : ℕ) (hw : wMask ∈ w4Masks) :
    bitCount 8 wMask = 4 := by
  unfold w4Masks at hw
  exact beq_iff_eq.mp (List.mem_filter.mp hw).2

theorem pairMult8_eq_sum_mask8 (A : Fin 25 → Fin 25 → ℤ) {S : Finset (Fin 25)}
    (T : Finset (Fin 25)) (ψ : Fin 8 ≃ {u // u ∈ S}) (i j : Fin 8) :
    pairMult8 A T ψ i j =
      ∑ t ∈ T, if (mask8 A ψ t).testBit i.val && (mask8 A ψ t).testBit j.val then 1 else 0 := by
  unfold pairMult8
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [testBit_mask8 A ψ t i, testBit_mask8 A ψ t j]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem mask8_pair_quad_identity :
    (w4Masks.all fun wMask =>
      (List.range 256).all fun m =>
        if bitCount 8 m == 3 then
          let z := bitCount 8 (m &&& wMask)
          2 * ((List.finRange 28).map fun k =>
            let p := pairs8.getD k.val (0, 0)
            if (wMask.testBit p.1 && wMask.testBit p.2) && (m.testBit p.1 && m.testBit p.2) then 1 else 0).sum ==
            z * (z - 1)
        else true) = true := by
  decide +kernel

end LeapsInBounds.Proofs.BookRamseyOneLow112
