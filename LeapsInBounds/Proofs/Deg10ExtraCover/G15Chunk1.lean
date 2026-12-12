module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk1

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G15
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 2585) (.node (.leaf 2329) (.leaf 2201))) (.node (.leaf 2073) (.leaf 1945))) (.node (.leaf 3353) (.node (.leaf 2969) (.leaf 2841)))) (.node (.node (.leaf 3481) (.leaf 3225)) (.node (.leaf 3097) (.leaf 2713)))) (.node (.leaf 1817) (.node (.leaf 1689) (.leaf 1561)))) (.leaf 2457)) (.node (.node (.node (.node (.node (.node (.node (.leaf 12823) (.leaf 12695)) (.node (.node (.leaf 13079) (.leaf 12951)) (.leaf 12439))) (.node (.node (.leaf 12183) (.leaf 11671)) (.node (.leaf 12311) (.node (.leaf 11927) (.leaf 11799))))) (.node (.leaf 13335) (.leaf 13463))) (.node (.leaf 12567) (.leaf 12055))) (.leaf 13207)) (.node (.node (.node (.node (.node (.node (.leaf 18050) (.leaf 18178)) (.node (.node (.leaf 17538) (.leaf 17666)) (.leaf 17794))) (.node (.leaf 17154) (.node (.leaf 16898) (.leaf 17410)))) (.node (.node (.leaf 16770) (.leaf 17282)) (.leaf 17026))) (.leaf 17922)) (.node (.node (.node (.node (.node (.leaf 7808) (.node (.leaf 7552) (.node (.leaf 8192) (.leaf 8320)))) (.node (.leaf 9088) (.leaf 8576))) (.node (.leaf 8448) (.leaf 8832))) (.node (.leaf 8704) (.leaf 8960))) (.node (.node (.leaf 7936) (.leaf 7680)) (.leaf 8064)))))) (.node (.node (.node (.node (.node (.node (.leaf 24579) (.node (.leaf 24459) (.leaf 24707))) (.node (.node (.leaf 24835) (.node (.leaf 24203) (.leaf 24843))) (.node (.leaf 24195) (.leaf 24323)))) (.node (.leaf 24715) (.leaf 24451))) (.node (.leaf 24587) (.leaf 24331))) (.node (.node (.node (.node (.leaf 5268) (.node (.node (.leaf 5914) (.leaf 5530)) (.leaf 5652))) (.node (.node (.node (.leaf 5786) (.leaf 5402)) (.leaf 5396)) (.node (.leaf 5780) (.leaf 6042)))) (.node (.node (.leaf 5658) (.leaf 5524)) (.leaf 5908))) (.node (.leaf 5274) (.leaf 6036)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3868) (.leaf 3740)) (.leaf 4252)) (.node (.node (.node (.leaf 3996) (.leaf 4764)) (.node (.leaf 5020) (.leaf 4636))) (.node (.leaf 4124) (.leaf 3612)))) (.node (.leaf 4892) (.leaf 4508))) (.node (.leaf 5148) (.leaf 4380))) (.node (.node (.node (.node (.node (.node (.leaf 15126) (.node (.leaf 13590) (.leaf 13718))) (.leaf 14358)) (.leaf 14870)) (.node (.node (.node (.leaf 15254) (.node (.leaf 13846) (.leaf 13974))) (.leaf 14486)) (.leaf 14998))) (.node (.leaf 14102) (.leaf 14614))) (.node (.leaf 14230) (.leaf 14742)))) (.node (.node (.node (.leaf 6549) (.leaf 6677)) (.node (.node (.leaf 7189) (.leaf 7445)) (.leaf 7317))) (.node (.node (.node (.leaf 6165) (.leaf 6293)) (.leaf 6421)) (.node (.node (.leaf 6805) (.leaf 7061)) (.leaf 6933))))))

theorem wits_ok :
    (candsFromU u1 trie1_lit opts0Tree_lit).zipAll (checkExtraWitness 7 [1, 1, 0] entryTree15) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp0 : u1.Mem p0) (hp1 : opts1Tree_lit.Mem p1) (hp2 : opts0Tree_lit.Mem p2)
    (hle01 : p0 ≤ p1) (h01 : interCount14 p0 p1 ≤ 1)
    (h02 : interCount14 p0 p2 + 12 ≤ bitCount14 p0 + bitCount14 p2)
    (h12 : interCount14 p1 p2 + 12 ≤ bitCount14 p1 + bitCount14 p2)
    (hdeg : maxColDegOK 7 [p0, p1, p2] = true) :
    ∃ aut ∈ autList 7, ∃ ep ∈ epList [1, 1, 0], ∃ M,
      (15, M) ∈ allEntries ∧
      M = combinedMasks 7 aut.2.2 (ep.map fun j => [p0, p1, p2].getD j 0) := by
  have hq : (queryTrieBT (bitsOfPws pws14 p0) trie1_lit 1).Mem p1 := by
    rw [← trie1_eq]
    exact mem_queryTrieBT_of_interCount14 hp1 h01
  have h01' : interPop14Fast p0 p1 ≤ 1 := by
    rw [interPop14Fast_eq]; exact h01
  have hfilt1 : ((queryTrieBT (bitsOfPws pws14 p0) trie1_lit 1).filter
      fun p1 => decide (p0 ≤ p1) && decide (interPop14Fast p0 p1 ≤ 1)).Mem p1 :=
    BTree.mem_filter hq (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hle01, h01'⟩)
  have h02' : interPop14Fast p0 p2 + 12 ≤ pop14Fast p0 + pop14Fast p2 := by
    rw [interPop14Fast_eq, pop14Fast_eq, pop14Fast_eq]; exact h02
  have h12' : interPop14Fast p1 p2 + 12 ≤ pop14Fast p1 + pop14Fast p2 := by
    rw [interPop14Fast_eq, pop14Fast_eq, pop14Fast_eq]; exact h12
  have hfilt2 : (opts0Tree_lit.filter fun p2 =>
      decide (interPop14Fast p0 p2 + 12 ≤ pop14Fast p0 + pop14Fast p2) &&
      decide (interPop14Fast p1 p2 + 12 ≤ pop14Fast p1 + pop14Fast p2) &&
      maxColDegOK 7 [p0, p1, p2]).Mem p2 :=
    BTree.mem_filter hp2 (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h02', h12'⟩, hdeg⟩)
  have hm : (candsFromU u1 trie1_lit opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt1 (BTree.mem_flatMap hfilt2 rfl))
  exact witness_of_zipAll_tree entryTree15_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk1
