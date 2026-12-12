module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk16

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G15
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf 535) (.leaf 407)) (.node (.node (.node (.leaf 1303) (.leaf 1175)) (.leaf 919)) (.node (.leaf 663) (.node (.leaf 151) (.leaf 23))))) (.node (.leaf 1047) (.leaf 279))) (.node (.leaf 1431) (.leaf 791))) (.node (.node (.node (.node (.node (.node (.leaf 10268) (.node (.leaf 11548) (.leaf 11420))) (.node (.node (.node (.leaf 11292) (.leaf 10780)) (.leaf 10908)) (.node (.leaf 10652) (.leaf 10396)))) (.leaf 11164)) (.node (.leaf 11036) (.leaf 10524))) (.node (.node (.node (.node (.leaf 16651) (.leaf 16523)) (.node (.node (.leaf 16395) (.leaf 16267)) (.leaf 16139))) (.node (.node (.leaf 15883) (.leaf 15755)) (.leaf 15499))) (.node (.leaf 16011) (.node (.leaf 15627) (.leaf 15371))))) (.node (.node (.node (.leaf 16021) (.node (.leaf 15893) (.leaf 15765))) (.node (.leaf 16405) (.leaf 16277))) (.node (.node (.node (.leaf 16661) (.leaf 16533)) (.node (.node (.leaf 15381) (.leaf 15637)) (.leaf 15509))) (.leaf 16149))))) (.node (.node (.node (.leaf 11140) (.node (.node (.leaf 10756) (.leaf 10884)) (.leaf 11268))) (.node (.node (.leaf 11396) (.node (.node (.leaf 11524) (.leaf 10244)) (.node (.leaf 10500) (.leaf 11012)))) (.node (.leaf 10372) (.leaf 10628)))) (.node (.node (.node (.leaf 1410) (.leaf 1026)) (.node (.node (.leaf 1154) (.leaf 898)) (.leaf 1282))) (.node (.node (.leaf 386) (.node (.node (.leaf 514) (.leaf 770)) (.leaf 258))) (.node (.node (.leaf 2) (.leaf 642)) (.leaf 130)))))

theorem wits_ok :
    (candsFromU u16 trie1_lit opts0Tree_lit).zipAll (checkExtraWitness 7 [1, 1, 0] entryTree15) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp0 : u16.Mem p0) (hp1 : opts1Tree_lit.Mem p1) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromU u16 trie1_lit opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt1 (BTree.mem_flatMap hfilt2 rfl))
  exact witness_of_zipAll_tree entryTree15_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk16
