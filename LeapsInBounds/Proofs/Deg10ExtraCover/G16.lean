module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G16Chunk0
public import LeapsInBounds.Proofs.Deg10ExtraCover.G16Chunk1
public import LeapsInBounds.Proofs.Deg10ExtraCover.G16Chunk2
public import LeapsInBounds.Proofs.Deg10ExtraCover.G16Chunk3
public import LeapsInBounds.Proofs.Deg10ExtraCover.G16Chunk4

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G16

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

private theorem mem_opts0 {p : ℕ}
    (hm : p < 2 ^ 14) (hhi : bitCount14 p ≤ 9) (hlo : 6 ≤ bitCount14 p)
    (hdiff : ∀ c ∈ colsList 8, 5 ≤ bitCount14 p - interCount14 p c) :
    opts0Tree_lit.Mem p := by
  rw [← opts0_eq]
  have hlen : (colsList 8).length = 8 := (colsList_spec 8 (by decide)).1
  exact mem_bbTree_of_valid' (L := 8) 9 6 5 (colsList 8) hlen p hm hhi hlo hdiff

theorem cover {p0 p1 : ℕ}
    (hm0 : p0 < 2 ^ 14) (hhi0 : bitCount14 p0 ≤ 9) (hlo0 : 6 ≤ bitCount14 p0)
    (hdiff0 : ∀ c ∈ colsList 8, 5 ≤ bitCount14 p0 - interCount14 p0 c)
    (hm1 : p1 < 2 ^ 14) (hhi1 : bitCount14 p1 ≤ 9) (hlo1 : 6 ≤ bitCount14 p1)
    (hdiff1 : ∀ c ∈ colsList 8, 5 ≤ bitCount14 p1 - interCount14 p1 c)
    (hle : p0 ≤ p1) (hinter : interCount14 p0 p1 + 13 ≤ bitCount14 p0 + bitCount14 p1)
    (hdeg : maxColDegOK 8 [p0, p1] = true) :
    ∃ aut ∈ autList 8, ∃ ep ∈ epList [0, 0], ∃ M,
      (16, M) ∈ allEntries ∧
      M = combinedMasks 8 aut.2.2 (ep.map fun j => [p0, p1].getD j 0) := by
  have hp0 := mem_opts0 hm0 hhi0 hlo0 hdiff0
  have hp1 := mem_opts0 hm1 hhi1 hlo1 hdiff1
  have hinter_fast : interPop14Fast p0 p1 + 13 ≤ pop14Fast p0 + pop14Fast p1 := by
    rw [interPop14Fast_eq, pop14Fast_eq, pop14Fast_eq]; exact hinter
  have hfilt : (opts0Tree_lit.filter fun p1 =>
      decide (p0 ≤ p1) &&
      decide (interPop14Fast p0 p1 + 13 ≤ pop14Fast p0 + pop14Fast p1) &&
      maxColDegOK 8 [p0, p1]).Mem p1 :=
    BTree.mem_filter hp1 (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hle, hinter_fast⟩, hdeg⟩)
  have hmem : slicesUnion.Mem (p0, p1) := by
    rw [← candPairs16_eq]
    unfold findCandPairs16
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt rfl)
  simp only [slicesUnion, BTree.Mem] at hmem
  rcases hmem with ((h0 | (h3 | h4)) | h2) | h1
  · exact G16Chunk0.exclude_mem h0
  · exact G16Chunk3.exclude_mem h3
  · exact G16Chunk4.exclude_mem h4
  · exact G16Chunk2.exclude_mem h2
  · exact G16Chunk1.exclude_mem h1

#print axioms cover

end LeapsInBounds.Proofs.Deg10ExtraCover.G16
