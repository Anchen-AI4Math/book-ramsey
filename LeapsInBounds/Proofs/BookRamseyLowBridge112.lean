module

public import LeapsInBounds.Proofs.BookRamseyLowValid112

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
theorem sum_map_fin28 (f : Fin 28 → ℕ) :
    ((List.finRange 28).map f).sum = ∑ i, f i := by
  have he : (List.finRange 28).toFinset = Finset.univ := by ext i; simp
  rw [← he, List.sum_toFinset _ (List.nodup_finRange 28)]
set_option maxHeartbeats 1800000 in
theorem dList_validDeficit28 {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hroot : RootPartition A r S T)
    (hT : T.card = 16) (hu_deg : ∀ u, u ≠ r → deg A u = 9)
    (hTdeg : ∀ s ∈ S, ((extNbrs A T s).card : ℤ) = 6)
    (hSdeg : ∀ t ∈ T, (∑ s ∈ S, A t s) = 3)
    {ψ : Fin 8 ≃ {u // u ∈ S}} (hC : C8Labeling A S ψ) :
    validDeficit28 (dList A T ψ) = true := by
  unfold validDeficit28
  simp only [Bool.and_eq_true, beq_iff_eq]
  have hbinS : ∀ t : Fin 25, ∀ s ∈ S, A t s = 0 ∨ A t s = 1 := fun t s _ => h.binary t s
  have hmt_bc : ∀ t ∈ T, bitCount 8 (mask8 A ψ t) = 3 := fun t ht =>
    bitCount_mask8 A ψ t (hSdeg t ht) (hbinS t)
  have hmt_lt : ∀ t : Fin 25, mask8 A ψ t < 256 := fun t => mask8_lt A ψ t
  have hbound : ∀ k : Fin 28,
      pairMult8 A T ψ
        ⟨(pairs8.getD k.val (0, 0)).1, Nat.lt_trans (pairs8_getD_pair k).1 (pairs8_getD_pair k).2⟩
        ⟨(pairs8.getD k.val (0, 0)).2, (pairs8_getD_pair k).2⟩ ≤ cap8.getD k.val 0 := by
    intro k
    rw [cap8_getD_eq k]
    exact pairMult8_le_cap h hroot hu_deg hC (pairs8_getD_pair k).1
  have hgetD_d : ∀ k : Fin 28,
      (dList A T ψ).getD k.val 0 = cap8.getD k.val 0 -
        pairMult8 A T ψ
          ⟨(pairs8.getD k.val (0, 0)).1, Nat.lt_trans (pairs8_getD_pair k).1 (pairs8_getD_pair k).2⟩
          ⟨(pairs8.getD k.val (0, 0)).2, (pairs8_getD_pair k).2⟩ := by
    intro k
    simp [dList, List.getD_eq_getElem?_getD]
  refine ⟨⟨⟨dList_len A T ψ, ?_⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro k _
    rw [hgetD_d k]
    exact decide_eq_true (Nat.sub_le _ _)
  · rw [List.all_eq_true]
    intro i _
    have hcap15 : ((List.finRange 28).map fun k =>
        let p := pairs8.getD k.val (0, 0)
        if p.1 == i.val || p.2 == i.val then cap8.getD k.val 0 else 0).sum = 15 := by
      have hc := List.all_eq_true.mp pairs8_row_sum_eq i (List.mem_finRange i)
      simpa [beq_iff_eq] using hc
    have hmult12 : ((List.finRange 28).map fun k =>
        let p := pairs8.getD k.val (0, 0)
        if p.1 == i.val || p.2 == i.val then
          pairMult8 A T ψ ⟨p.1, Nat.lt_trans (pairs8_getD_pair k).1 (pairs8_getD_pair k).2⟩ ⟨p.2, (pairs8_getD_pair k).2⟩
        else 0).sum = 12 := by
      rw [sum_map_fin28]
      have hterm : (∑ k : Fin 28,
          (let p := pairs8.getD k.val (0, 0)
          if p.1 == i.val || p.2 == i.val then
            pairMult8 A T ψ ⟨p.1, Nat.lt_trans (pairs8_getD_pair k).1 (pairs8_getD_pair k).2⟩ ⟨p.2, (pairs8_getD_pair k).2⟩
          else 0)) =
          ∑ k : Fin 28, ∑ t ∈ T,
            let p := pairs8.getD k.val (0, 0)
            if (p.1 == i.val || p.2 == i.val) &&
              ((mask8 A ψ t).testBit p.1 && (mask8 A ψ t).testBit p.2) then 1 else 0 := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp only
        split_ifs with hpi
        · rw [pairMult8_eq_sum_mask8]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          simp only [Bool.and_eq_true, hpi, true_and]
        · rw [Finset.sum_eq_zero]; intro t _; simp only [Bool.and_eq_true, hpi, Bool.false_eq_true, false_and, ↓reduceIte]
      rw [hterm, Finset.sum_comm]
      have hinner : ∀ t ∈ T,
          (∑ k : Fin 28,
            let p := pairs8.getD k.val (0, 0)
            if (p.1 == i.val || p.2 == i.val) &&
              ((mask8 A ψ t).testBit p.1 && (mask8 A ψ t).testBit p.2) then 1 else 0) =
            if (mask8 A ψ t).testBit i.val then 2 else 0 := by
        intro t ht
        have hid := List.all_eq_true.mp mask8_pair_row_identity (mask8 A ψ t)
          (List.mem_range.mpr (hmt_lt t))
        rw [if_pos (beq_iff_eq.mpr (hmt_bc t ht))] at hid
        have hid_i := beq_iff_eq.mp (List.all_eq_true.mp hid i (List.mem_finRange i))
        simpa only [sum_map_fin28] using hid_i
      rw [Finset.sum_congr rfl hinner]
      have hsum2 : (∑ t ∈ T, if (mask8 A ψ t).testBit i.val = true then (2 : ℕ) else 0) =
          2 * (extNbrs A T (ψ i).1).card := by
        have hp : ∀ t ∈ T,
            (if (mask8 A ψ t).testBit i.val = true then (2 : ℕ) else 0) =
              2 * (if A (ψ i).1 t = 1 then 1 else 0) := by
          intro t _
          rw [testBit_mask8, h.symm t (ψ i).1]
          simp only [decide_eq_true_eq]; split_ifs <;> omega
        rw [Finset.sum_congr rfl hp, ← Finset.mul_sum]
        unfold extNbrs
        rw [Finset.card_filter]
      have hi6 := hTdeg (ψ i).1 (ψ i).2
      omega
    have hsplit_sum : ((List.finRange 28).map fun k =>
        let p := pairs8.getD k.val (0, 0)
        if p.1 == i.val || p.2 == i.val then (dList A T ψ).getD k.val 0 else 0).sum +
        ((List.finRange 28).map fun k =>
          let p := pairs8.getD k.val (0, 0)
          if p.1 == i.val || p.2 == i.val then
            pairMult8 A T ψ ⟨p.1, Nat.lt_trans (pairs8_getD_pair k).1 (pairs8_getD_pair k).2⟩ ⟨p.2, (pairs8_getD_pair k).2⟩
          else 0).sum =
        ((List.finRange 28).map fun k =>
          let p := pairs8.getD k.val (0, 0)
          if p.1 == i.val || p.2 == i.val then cap8.getD k.val 0 else 0).sum := by
      simp only [sum_map_fin28]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)

      split_ifs
      · rw [hgetD_d k]; exact Nat.sub_add_cancel (hbound k)
      · simp
    apply beq_iff_eq.mpr; rw [hmult12, hcap15] at hsplit_sum; exact (show ∀ n : ℕ, n + 12 = 15 → n = 3 by omega) _ hsplit_sum
  · rw [List.all_eq_true]
    intro wMask hwMask
    unfold quad4SubOK
    rw [decide_eq_true_eq]
    have hm_sum_ge : 8 ≤ ((List.finRange 28).map fun k =>
        let p := pairs8.getD k.val (0, 0)
        if wMask.testBit p.1 && wMask.testBit p.2 then
          pairMult8 A T ψ ⟨p.1, Nat.lt_trans (pairs8_getD_pair k).1 (pairs8_getD_pair k).2⟩ ⟨p.2, (pairs8_getD_pair k).2⟩
        else 0).sum := by
      have hm_eq : ((List.finRange 28).map fun k =>
          let p := pairs8.getD k.val (0, 0)
          if wMask.testBit p.1 && wMask.testBit p.2 then
            pairMult8 A T ψ ⟨p.1, Nat.lt_trans (pairs8_getD_pair k).1 (pairs8_getD_pair k).2⟩ ⟨p.2, (pairs8_getD_pair k).2⟩
          else 0).sum =
          ∑ t ∈ T, ∑ k : Fin 28,
            let p := pairs8.getD k.val (0, 0)
            if (wMask.testBit p.1 && wMask.testBit p.2) &&
              ((mask8 A ψ t).testBit p.1 && (mask8 A ψ t).testBit p.2) then 1 else 0 := by
        rw [sum_map_fin28]
        have ht : (∑ k : Fin 28,
            let p := pairs8.getD k.val (0, 0)
            if wMask.testBit p.1 && wMask.testBit p.2 then
              pairMult8 A T ψ ⟨p.1, Nat.lt_trans (pairs8_getD_pair k).1 (pairs8_getD_pair k).2⟩ ⟨p.2, (pairs8_getD_pair k).2⟩
            else 0) =
            ∑ k : Fin 28, ∑ t ∈ T,
              let p := pairs8.getD k.val (0, 0)
              if (wMask.testBit p.1 && wMask.testBit p.2) &&
                ((mask8 A ψ t).testBit p.1 && (mask8 A ψ t).testBit p.2) then 1 else 0 := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          dsimp only
          split_ifs with hw
          · rw [pairMult8_eq_sum_mask8]
            refine Finset.sum_congr rfl (fun t _ => by simp only [Bool.and_eq_true, hw, true_and])
          · rw [Finset.sum_eq_zero]; intro t _; simp only [Bool.and_eq_true, hw, Bool.false_eq_true, false_and, ↓reduceIte]
        rw [ht, Finset.sum_comm]
      have hinner : ∀ t ∈ T,
          2 * (∑ k : Fin 28,
            let p := pairs8.getD k.val (0, 0)
            if (wMask.testBit p.1 && wMask.testBit p.2) &&
              ((mask8 A ψ t).testBit p.1 && (mask8 A ψ t).testBit p.2) then 1 else 0) =
            bitCount 8 (mask8 A ψ t &&& wMask) * (bitCount 8 (mask8 A ψ t &&& wMask) - 1) := by
        intro t ht
        have hid := List.all_eq_true.mp (List.all_eq_true.mp mask8_pair_quad_identity wMask hwMask)
          (mask8 A ψ t) (List.mem_range.mpr (hmt_lt t))
        rw [if_pos (beq_iff_eq.mpr (hmt_bc t ht))] at hid
        have hid_eq := beq_iff_eq.mp hid
        simpa only [sum_map_fin28] using hid_eq
      have hquad_z : ∀ z : ℕ, 2 * z ≤ z * (z - 1) + 2 := fun z => by

        by_cases small : z ≤ 2
        · interval_cases z <;> decide
        · exact le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left z (by omega : 2 ≤ z - 1)) (Nat.le_add_right _ 2)
      have hsum_z : (∑ t ∈ T, bitCount 8 (mask8 A ψ t &&& wMask)) = 24 := by
        have hz_eq : (∑ t ∈ T, bitCount 8 (mask8 A ψ t &&& wMask)) =
            ∑ i : Fin 8, if wMask.testBit i.val then (extNbrs A T (ψ i).1).card else 0 := by
          have hp : ∀ t ∈ T, bitCount 8 (mask8 A ψ t &&& wMask) =
              ∑ i : Fin 8, if wMask.testBit i.val && (mask8 A ψ t).testBit i.val then 1 else 0 := by
            intro t _
            rw [bitCount_eq_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Nat.testBit_and, Bool.and_comm]
          rw [Finset.sum_congr rfl hp, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hwi : wMask.testBit i.val = true
          · simp only [hwi, Bool.true_and, ↓reduceIte]
            unfold extNbrs
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl (fun t _ => ?_)
            simp only [testBit_mask8, decide_eq_true_eq, h.symm t (ψ i).1]
          · simp [Bool.eq_false_iff.mpr hwi]
        rw [hz_eq]
        have hpt6 : (∑ i : Fin 8, if wMask.testBit i.val then (extNbrs A T (ψ i).1).card else 0) =
            6 * bitCount 8 wMask := by
          rw [bitCount_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi6 := hTdeg (ψ i).1 (ψ i).2
          split_ifs <;> omega
        rw [hpt6, w4Masks_bitCount4 wMask hwMask]
      have hsum_ineq : 2 * (∑ t ∈ T, bitCount 8 (mask8 A ψ t &&& wMask)) ≤
          2 * (∑ t ∈ T, ∑ k : Fin 28,
            let p := pairs8.getD k.val (0, 0)
            if (wMask.testBit p.1 && wMask.testBit p.2) &&
              ((mask8 A ψ t).testBit p.1 && (mask8 A ψ t).testBit p.2) then 1 else 0) + 2 * T.card := by
        calc 2 * (∑ t ∈ T, bitCount 8 (mask8 A ψ t &&& wMask))
            = ∑ t ∈ T, 2 * bitCount 8 (mask8 A ψ t &&& wMask) := by rw [Finset.mul_sum]
          _ ≤ ∑ t ∈ T, (bitCount 8 (mask8 A ψ t &&& wMask) * (bitCount 8 (mask8 A ψ t &&& wMask) - 1) + 2) :=
              Finset.sum_le_sum (fun t _ => hquad_z _)
          _ = (∑ t ∈ T, 2 * ∑ k : Fin 28,
                let p := pairs8.getD k.val (0, 0)
                if (wMask.testBit p.1 && wMask.testBit p.2) &&
                  ((mask8 A ψ t).testBit p.1 && (mask8 A ψ t).testBit p.2) then 1 else 0) + 2 * T.card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm T.card 2]
              apply congrArg (fun n : ℕ => n + 2 * T.card)
              exact Finset.sum_congr rfl (fun t ht => (hinner t ht).symm)
          _ = _ := by rw [Finset.mul_sum]
      rw [hsum_z, hT, ← hm_eq] at hsum_ineq
      exact (show ∀ n : ℕ, 2 * 24 ≤ 2 * n + 2 * 16 → 8 ≤ n by omega) _ hsum_ineq
    have hsplit : ((List.finRange 28).map fun k =>
        let p := pairs8.getD k.val (0, 0)
        if wMask.testBit p.1 && wMask.testBit p.2 then (dList A T ψ).getD k.val 0 else 0).sum +
        ((List.finRange 28).map fun k =>
          let p := pairs8.getD k.val (0, 0)
          if wMask.testBit p.1 && wMask.testBit p.2 then
            pairMult8 A T ψ ⟨p.1, Nat.lt_trans (pairs8_getD_pair k).1 (pairs8_getD_pair k).2⟩ ⟨p.2, (pairs8_getD_pair k).2⟩
          else 0).sum =
        ((List.finRange 28).map fun k =>
          let p := pairs8.getD k.val (0, 0)
          if wMask.testBit p.1 && wMask.testBit p.2 then cap8.getD k.val 0 else 0).sum := by
      simp only [sum_map_fin28]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)

      split_ifs
      · rw [hgetD_d k]; exact Nat.sub_add_cancel (hbound k)
      · simp
    exact le_trans (Nat.add_le_add_left hm_sum_ge _) (le_of_eq hsplit)

#print axioms dList_validDeficit28
end LeapsInBounds.Proofs.BookRamseyOneLow112
