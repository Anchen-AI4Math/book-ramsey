module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk4

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G15
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 3351) (.leaf 2839)) (.node (.leaf 3223) (.leaf 2711))) (.node (.node (.node (.leaf 2455) (.leaf 2327)) (.leaf 2071)) (.node (.leaf 1815) (.node (.leaf 1687) (.leaf 1559))))) (.leaf 2967)) (.node (.node (.node (.leaf 2583) (.leaf 2199)) (.leaf 1943)) (.node (.leaf 3479) (.leaf 3095)))) (.node (.node (.node (.leaf 24321) (.node (.node (.leaf 24457) (.node (.leaf 24329) (.leaf 24201))) (.node (.leaf 24713) (.leaf 24449)))) (.node (.leaf 24577) (.leaf 24585))) (.node (.leaf 24705) (.node (.node (.leaf 24833) (.leaf 24841)) (.leaf 24193))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 11676) (.leaf 11804)) (.node (.leaf 13340) (.leaf 13468))) (.node (.node (.node (.leaf 13212) (.leaf 12828)) (.leaf 13084)) (.node (.leaf 12572) (.leaf 12060)))) (.node (.leaf 12444) (.leaf 11932))) (.node (.node (.leaf 12700) (.leaf 12188)) (.node (.leaf 12956) (.leaf 12316)))) (.node (.node (.node (.node (.node (.leaf 17152) (.node (.leaf 16896) (.leaf 17408))) (.node (.node (.leaf 16768) (.leaf 17280)) (.leaf 17024))) (.node (.node (.leaf 18048) (.leaf 17536)) (.leaf 17920))) (.leaf 17792)) (.node (.leaf 18176) (.leaf 17664)))) (.node (.node (.node (.node (.leaf 4122) (.leaf 3610)) (.node (.node (.leaf 3866) (.node (.node (.leaf 4378) (.leaf 3994)) (.leaf 5018))) (.node (.leaf 4890) (.leaf 4506)))) (.node (.leaf 4250) (.leaf 5146))) (.node (.leaf 3738) (.node (.leaf 4762) (.leaf 4634)))))) (.node (.node (.node (.node (.leaf 28) (.node (.node (.node (.leaf 796) (.leaf 540)) (.leaf 1308)) (.node (.leaf 1052) (.leaf 284)))) (.node (.node (.leaf 924) (.leaf 156)) (.leaf 1436))) (.node (.leaf 412) (.node (.leaf 1180) (.leaf 668)))) (.node (.node (.node (.node (.leaf 10650) (.leaf 10394)) (.node (.node (.node (.node (.leaf 11034) (.node (.leaf 10522) (.leaf 10266))) (.leaf 11546)) (.leaf 11290)) (.leaf 11162))) (.leaf 10906)) (.node (.leaf 11418) (.leaf 10778))))

theorem wits_ok :
    (candsFromU u4 trie1_lit opts0Tree_lit).zipAll (checkExtraWitness 7 [1, 1, 0] entryTree15) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp0 : u4.Mem p0) (hp1 : opts1Tree_lit.Mem p1) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromU u4 trie1_lit opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt1 (BTree.mem_flatMap hfilt2 rfl))
  exact witness_of_zipAll_tree entryTree15_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk4
