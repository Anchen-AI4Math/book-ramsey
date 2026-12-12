module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk0
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk1
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk2
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk3
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk4
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk5
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk6
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk7
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk8
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk9
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk10
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk11
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk12
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk13
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk14
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk15
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk16
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk17
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk18

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G15

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

private theorem mem_opts1 {p : ℕ}
    (hm : p < 2 ^ 14) (hhi : bitCount14 p ≤ 8) (hlo : 5 ≤ bitCount14 p)
    (hdiff : ∀ c ∈ colsList 7, 4 ≤ bitCount14 p - interCount14 p c) :
    opts1Tree_lit.Mem p := by
  rw [← opts1_eq]
  have hlen : (colsList 7).length = 7 := (colsList_spec 7 (by decide)).1
  exact mem_bbTree_of_valid' (L := 7) 8 5 4 (colsList 7) hlen p hm hhi hlo hdiff

private theorem mem_opts0 {p : ℕ}
    (hm : p < 2 ^ 14) (hhi : bitCount14 p ≤ 9) (hlo : 6 ≤ bitCount14 p)
    (hdiff : ∀ c ∈ colsList 7, 5 ≤ bitCount14 p - interCount14 p c) :
    opts0Tree_lit.Mem p := by
  rw [← opts0_eq]
  have hlen : (colsList 7).length = 7 := (colsList_spec 7 (by decide)).1
  exact mem_bbTree_of_valid' (L := 7) 9 6 5 (colsList 7) hlen p hm hhi hlo hdiff

theorem cover {p0 p1 p2 : ℕ}
    (hm0 : p0 < 2 ^ 14) (hhi0 : bitCount14 p0 ≤ 8) (hlo0 : 5 ≤ bitCount14 p0)
    (hdiff0 : ∀ c ∈ colsList 7, 4 ≤ bitCount14 p0 - interCount14 p0 c)
    (hm1 : p1 < 2 ^ 14) (hhi1 : bitCount14 p1 ≤ 8) (hlo1 : 5 ≤ bitCount14 p1)
    (hdiff1 : ∀ c ∈ colsList 7, 4 ≤ bitCount14 p1 - interCount14 p1 c)
    (hm2 : p2 < 2 ^ 14) (hhi2 : bitCount14 p2 ≤ 9) (hlo2 : 6 ≤ bitCount14 p2)
    (hdiff2 : ∀ c ∈ colsList 7, 5 ≤ bitCount14 p2 - interCount14 p2 c)
    (hle01 : p0 ≤ p1) (h01 : interCount14 p0 p1 ≤ 1)
    (h02 : interCount14 p0 p2 + 12 ≤ bitCount14 p0 + bitCount14 p2)
    (h12 : interCount14 p1 p2 + 12 ≤ bitCount14 p1 + bitCount14 p2)
    (hdeg : maxColDegOK 7 [p0, p1, p2] = true) :
    ∃ aut ∈ autList 7, ∃ ep ∈ epList [1, 1, 0], ∃ M,
      (15, M) ∈ allEntries ∧
      M = combinedMasks 7 aut.2.2 (ep.map fun j => [p0, p1, p2].getD j 0) := by
  have hp0 := mem_opts1 hm0 hhi0 hlo0 hdiff0
  have hp1 := mem_opts1 hm1 hhi1 hlo1 hdiff1
  have hp2 := mem_opts0 hm2 hhi2 hlo2 hdiff2
  rw [opts1_split_eq] at hp0
  simp only [uUnion, BTree.Mem] at hp0
  rcases hp0 with ((h0 | (hs12 | h17)) | ((h3 | h18) | ((h5 | h15) | h10))) | (((h1 | h16) | ((h4 | (h9 | h14)) | h6)) | ((((h2 | h13) | h11) | h8) | h7))
  · exact G15Chunk0.exclude_mem h0 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk12.exclude_mem hs12 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk17.exclude_mem h17 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk3.exclude_mem h3 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk18.exclude_mem h18 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk5.exclude_mem h5 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk15.exclude_mem h15 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk10.exclude_mem h10 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk1.exclude_mem h1 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk16.exclude_mem h16 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk4.exclude_mem h4 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk9.exclude_mem h9 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk14.exclude_mem h14 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk6.exclude_mem h6 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk2.exclude_mem h2 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk13.exclude_mem h13 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk11.exclude_mem h11 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk8.exclude_mem h8 hp1 hp2 hle01 h01 h02 h12 hdeg
  · exact G15Chunk7.exclude_mem h7 hp1 hp2 hle01 h01 h02 h12 hdeg

#print axioms cover

end LeapsInBounds.Proofs.Deg10ExtraCover.G15
