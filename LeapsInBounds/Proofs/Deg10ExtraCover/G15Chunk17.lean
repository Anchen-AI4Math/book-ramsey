module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk17

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G15
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 5905) (.leaf 5777)) (.leaf 6033)) (.leaf 5271)) (.node (.node (.node (.leaf 5783) (.leaf 5655)) (.leaf 5399)) (.node (.leaf 5521) (.leaf 5393)))) (.node (.leaf 6039) (.leaf 5265))) (.node (.node (.leaf 5911) (.leaf 5527)) (.leaf 5649))) (.node (.node (.node (.node (.node (.node (.node (.leaf 13596) (.leaf 13852)) (.node (.leaf 15132) (.node (.leaf 15260) (.leaf 15004)))) (.leaf 14876)) (.node (.node (.leaf 14364) (.leaf 13724)) (.node (.leaf 14492) (.leaf 13980)))) (.node (.leaf 14748) (.leaf 14236))) (.node (.leaf 14620) (.leaf 14108))) (.node (.node (.node (.node (.node (.leaf 16128) (.node (.leaf 16384) (.leaf 16256))) (.node (.leaf 16640) (.leaf 16512))) (.node (.leaf 15360) (.node (.leaf 15616) (.leaf 16000)))) (.node (.node (.leaf 15488) (.leaf 15872)) (.leaf 15744))) (.node (.node (.node (.node (.node (.leaf 8203) (.leaf 7819)) (.node (.leaf 7563) (.node (.node (.leaf 8971) (.leaf 8843)) (.leaf 8715)))) (.node (.leaf 9099) (.leaf 8587))) (.node (.leaf 8459) (.leaf 8331))) (.node (.node (.leaf 8075) (.leaf 7947)) (.leaf 7691)))))) (.node (.node (.node (.node (.node (.leaf 16669) (.leaf 16541)) (.node (.node (.leaf 16413) (.leaf 16285)) (.leaf 16157))) (.node (.node (.node (.leaf 16029) (.leaf 15901)) (.leaf 15773)) (.node (.node (.leaf 15645) (.leaf 15517)) (.leaf 15389)))) (.node (.node (.leaf 11399) (.node (.node (.leaf 10759) (.leaf 10887)) (.node (.leaf 10631) (.leaf 10375)))) (.node (.node (.leaf 11143) (.node (.node (.leaf 11015) (.node (.leaf 10503) (.leaf 10247))) (.leaf 11527))) (.leaf 11271)))) (.node (.node (.leaf 393) (.node (.node (.leaf 1161) (.leaf 905)) (.node (.leaf 649) (.node (.leaf 137) (.leaf 9))))) (.node (.node (.node (.leaf 1417) (.leaf 1033)) (.node (.leaf 265) (.node (.leaf 777) (.leaf 521)))) (.leaf 1289))))

theorem wits_ok :
    (candsFromU u17 trie1_lit opts0Tree_lit).zipAll (checkExtraWitness 7 [1, 1, 0] entryTree15) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp0 : u17.Mem p0) (hp1 : opts1Tree_lit.Mem p1) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromU u17 trie1_lit opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt1 (BTree.mem_flatMap hfilt2 rfl))
  exact witness_of_zipAll_tree entryTree15_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk17
