module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk0
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk1
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk2
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk3
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk4
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk5
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk6
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk7
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk8
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk9
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk10
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk11
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk12
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk13
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk14
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk15
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk16
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk17
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk18
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk19
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk20
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk21
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk22
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk23
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk24
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk25
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk26
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk27
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk28
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk29
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk30
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk31
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk32
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk33
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk34
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk35
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk36
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk37

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

private theorem mem_opts0 {p : ℕ}
    (hm : p < 2 ^ 14) (hhi : bitCount14 p ≤ 9) (hlo : 6 ≤ bitCount14 p)
    (hdiff : ∀ c ∈ colsList 7, 5 ≤ bitCount14 p - interCount14 p c) :
    opts0Tree_lit.Mem p := by
  rw [← opts0_eq]
  have hlen : (colsList 7).length = 7 := (colsList_spec 7 (by decide)).1
  exact mem_bbTree_of_valid' (L := 7) 9 6 5 (colsList 7) hlen p hm hhi hlo hdiff

theorem cover {p0 p1 p2 : ℕ}
    (hm0 : p0 < 2 ^ 14) (hhi0 : bitCount14 p0 ≤ 9) (hlo0 : 6 ≤ bitCount14 p0)
    (hdiff0 : ∀ c ∈ colsList 7, 5 ≤ bitCount14 p0 - interCount14 p0 c)
    (hm1 : p1 < 2 ^ 14) (hhi1 : bitCount14 p1 ≤ 9) (hlo1 : 6 ≤ bitCount14 p1)
    (hdiff1 : ∀ c ∈ colsList 7, 5 ≤ bitCount14 p1 - interCount14 p1 c)
    (hm2 : p2 < 2 ^ 14) (hhi2 : bitCount14 p2 ≤ 9) (hlo2 : 6 ≤ bitCount14 p2)
    (hdiff2 : ∀ c ∈ colsList 7, 5 ≤ bitCount14 p2 - interCount14 p2 c)
    (hle01 : p0 ≤ p1) (hle12 : p1 ≤ p2)
    (h01 : interCount14 p0 p1 + 13 ≤ bitCount14 p0 + bitCount14 p1)
    (h02 : interCount14 p0 p2 + 13 ≤ bitCount14 p0 + bitCount14 p2)
    (h12 : interCount14 p1 p2 + 13 ≤ bitCount14 p1 + bitCount14 p2)
    (hdeg : maxColDegOK 7 [p0, p1, p2] = true) :
    ∃ aut ∈ autList 7, ∃ ep ∈ epList [0, 0, 0], ∃ M,
      (14, M) ∈ allEntries ∧
      M = combinedMasks 7 aut.2.2 (ep.map fun j => [p0, p1, p2].getD j 0) := by
  have hp0 := mem_opts0 hm0 hhi0 hlo0 hdiff0
  have hp1 := mem_opts0 hm1 hhi1 hlo1 hdiff1
  have hp2 := mem_opts0 hm2 hhi2 hlo2 hdiff2
  have h01' : interPop14Fast p0 p1 + 13 ≤ pop14Fast p0 + pop14Fast p1 := by
    rw [interPop14Fast_eq, pop14Fast_eq, pop14Fast_eq]; exact h01
  have hfilt : (opts0Tree_lit.filter fun p1 =>
      decide (p0 ≤ p1) &&
      decide (interPop14Fast p0 p1 + 13 ≤ pop14Fast p0 + pop14Fast p1)).Mem p1 :=
    BTree.mem_filter hp1 (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hle01, h01'⟩)
  have hpair : slicesUnion.Mem (p0, p1) := by
    rw [← bluePairs14_eq]
    unfold findBluePairs14
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt rfl)
  simp only [slicesUnion, BTree.Mem] at hpair
  rcases hpair with ((hs0 | ((((hs6 | hs36) | hs31) | hs18) | (((hs8 | hs37) | hs22) | hs19))) | (((((hs3 | (hs28 | hs34)) | ((hs13 | hs30) | hs17)) | hs12) | hs11) | ((hs5 | hs26) | hs21))) | ((((((hs1 | hs35) | (((hs14 | hs33) | hs24) | hs16)) | hs9) | hs7) | (((hs4 | (hs23 | hs29)) | ((hs15 | hs32) | hs25)) | hs10)) | ((hs2 | hs27) | hs20))
  · exact G14Chunk0.exclude_mem hs0 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk6.exclude_mem hs6 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk36.exclude_mem hs36 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk31.exclude_mem hs31 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk18.exclude_mem hs18 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk8.exclude_mem hs8 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk37.exclude_mem hs37 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk22.exclude_mem hs22 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk19.exclude_mem hs19 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk3.exclude_mem hs3 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk28.exclude_mem hs28 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk34.exclude_mem hs34 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk13.exclude_mem hs13 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk30.exclude_mem hs30 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk17.exclude_mem hs17 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk12.exclude_mem hs12 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk11.exclude_mem hs11 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk5.exclude_mem hs5 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk26.exclude_mem hs26 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk21.exclude_mem hs21 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk1.exclude_mem hs1 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk35.exclude_mem hs35 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk14.exclude_mem hs14 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk33.exclude_mem hs33 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk24.exclude_mem hs24 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk16.exclude_mem hs16 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk9.exclude_mem hs9 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk7.exclude_mem hs7 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk4.exclude_mem hs4 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk23.exclude_mem hs23 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk29.exclude_mem hs29 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk15.exclude_mem hs15 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk32.exclude_mem hs32 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk25.exclude_mem hs25 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk10.exclude_mem hs10 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk2.exclude_mem hs2 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk27.exclude_mem hs27 hp2 hle12 h02 h12 hdeg
  · exact G14Chunk20.exclude_mem hs20 hp2 hle12 h02 h12 hdeg

#print axioms cover

end LeapsInBounds.Proofs.Deg10ExtraCover.G14
