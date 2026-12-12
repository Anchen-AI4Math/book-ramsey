module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk12

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G15
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 24192) (.node (.leaf 24448) (.leaf 24328))) (.node (.leaf 24832) (.node (.node (.leaf 24200) (.leaf 24712)) (.leaf 24840)))) (.leaf 24584)) (.node (.leaf 24320) (.leaf 24576))) (.node (.leaf 24456) (.leaf 24704))) (.node (.node (.node (.node (.node (.node (.leaf 2322) (.node (.leaf 3218) (.leaf 3346))) (.node (.leaf 2066) (.node (.leaf 2706) (.leaf 2834)))) (.node (.node (.leaf 3474) (.leaf 2194)) (.node (.node (.leaf 3090) (.leaf 1938)) (.leaf 2578)))) (.leaf 2962)) (.leaf 2450)) (.node (.node (.leaf 1554) (.leaf 1810)) (.leaf 1682)))) (.node (.node (.node (.node (.node (.node (.leaf 532) (.node (.leaf 1300) (.leaf 20))) (.node (.leaf 404) (.node (.leaf 660) (.leaf 1172)))) (.node (.leaf 148) (.leaf 916))) (.node (.leaf 788) (.leaf 1428))) (.node (.leaf 276) (.leaf 1044))) (.node (.node (.node (.node (.node (.node (.leaf 12820) (.node (.leaf 13332) (.leaf 11668))) (.node (.leaf 13076) (.node (.leaf 13460) (.leaf 11796)))) (.node (.node (.leaf 12180) (.leaf 12692)) (.node (.leaf 12308) (.leaf 12948)))) (.node (.leaf 11924) (.leaf 12436))) (.leaf 13204)) (.node (.leaf 12052) (.leaf 12564))))) (.node (.node (.node (.node (.node (.node (.leaf 3862) (.node (.node (.leaf 5014) (.leaf 3606)) (.node (.leaf 3990) (.leaf 4118)))) (.node (.leaf 3734) (.node (.leaf 4630) (.leaf 4758)))) (.leaf 4246)) (.node (.leaf 4374) (.leaf 5142))) (.node (.leaf 4502) (.leaf 4886))) (.node (.node (.node (.node (.node (.node (.leaf 11286) (.node (.node (.leaf 11542) (.node (.leaf 10262) (.leaf 10390))) (.leaf 10646))) (.node (.leaf 10774) (.leaf 11414))) (.leaf 10902)) (.node (.leaf 10518) (.leaf 11030))) (.leaf 11158)) (.node (.node (.node (.node (.node (.leaf 18057) (.leaf 17545)) (.node (.node (.leaf 17417) (.node (.leaf 17289) (.leaf 17161))) (.node (.node (.leaf 17033) (.leaf 16905)) (.leaf 16777)))) (.node (.leaf 18185) (.leaf 17673))) (.leaf 17801)) (.leaf 17929))))

theorem wits_ok :
    (candsFromU u12 trie1_lit opts0Tree_lit).zipAll (checkExtraWitness 7 [1, 1, 0] entryTree15) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp0 : u12.Mem p0) (hp1 : opts1Tree_lit.Mem p1) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromU u12 trie1_lit opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt1 (BTree.mem_flatMap hfilt2 rfl))
  exact witness_of_zipAll_tree entryTree15_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk12
