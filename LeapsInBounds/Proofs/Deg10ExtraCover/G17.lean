module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk0
public import LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk1
public import LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk2
public import LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk3
public import LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk4
public import LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk5
public import LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk6
public import LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk7

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G17

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

private theorem mem_opts1 {p : ℕ}
    (hm : p < 2 ^ 14) (hhi : bitCount14 p ≤ 8) (hlo : 5 ≤ bitCount14 p)
    (hdiff : ∀ c ∈ colsList 8, 4 ≤ bitCount14 p - interCount14 p c) :
    opts1Tree_lit.Mem p := by
  rw [← opts1_eq]
  have hlen : (colsList 8).length = 8 := (colsList_spec 8 (by decide)).1
  exact mem_bbTree_of_valid' (L := 8) 8 5 4 (colsList 8) hlen p hm hhi hlo hdiff

theorem cover {p0 p1 : ℕ}
    (hm0 : p0 < 2 ^ 14) (hhi0 : bitCount14 p0 ≤ 8) (hlo0 : 5 ≤ bitCount14 p0)
    (hdiff0 : ∀ c ∈ colsList 8, 4 ≤ bitCount14 p0 - interCount14 p0 c)
    (hm1 : p1 < 2 ^ 14) (hhi1 : bitCount14 p1 ≤ 8) (hlo1 : 5 ≤ bitCount14 p1)
    (hdiff1 : ∀ c ∈ colsList 8, 4 ≤ bitCount14 p1 - interCount14 p1 c)
    (hle : p0 ≤ p1) (hinter : interCount14 p0 p1 ≤ 1)
    (hdeg : maxColDegOK 8 [p0, p1] = true) :
    ∃ aut ∈ autList 8, ∃ ep ∈ epList [1, 1], ∃ M,
      (17, M) ∈ allEntries ∧
      M = combinedMasks 8 aut.2.2 (ep.map fun j => [p0, p1].getD j 0) := by
  have hp0 := mem_opts1 hm0 hhi0 hlo0 hdiff0
  have hp1 := mem_opts1 hm1 hhi1 hlo1 hdiff1
  rw [opts1_split_eq] at hp0
  simp only [uUnion, BTree.Mem] at hp0
  rcases hp0 with ((h0 | (h4 | h7)) | (h2 | h6)) | ((h1 | h5) | h3)
  · exact G17Chunk0.exclude_mem h0 hp1 hle hinter hdeg
  · exact G17Chunk4.exclude_mem h4 hp1 hle hinter hdeg
  · exact G17Chunk7.exclude_mem h7 hp1 hle hinter hdeg
  · exact G17Chunk2.exclude_mem h2 hp1 hle hinter hdeg
  · exact G17Chunk6.exclude_mem h6 hp1 hle hinter hdeg
  · exact G17Chunk1.exclude_mem h1 hp1 hle hinter hdeg
  · exact G17Chunk5.exclude_mem h5 hp1 hle hinter hdeg
  · exact G17Chunk3.exclude_mem h3 hp1 hle hinter hdeg

#print axioms cover

end LeapsInBounds.Proofs.Deg10ExtraCover.G17
