module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G17Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk6

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G17
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.leaf 2590) (.node (.leaf 1950) (.node (.node (.node (.node (.leaf 10) (.leaf 134)) (.leaf 6)) (.node (.node (.node (.node (.leaf 518) (.leaf 265)) (.leaf 393)) (.leaf 390)) (.leaf 262))) (.node (.node (.node (.leaf 770) (.leaf 642)) (.leaf 646)) (.node (.node (.leaf 1665) (.leaf 1541)) (.leaf 1537)))))) (.node (.node (.node (.node (.leaf 913) (.leaf 920)) (.leaf 1043)) (.node (.node (.node (.node (.node (.leaf 3084) (.leaf 3212)) (.leaf 3334)) (.leaf 3206)) (.leaf 3078)) (.node (.node (.node (.node (.leaf 3333) (.leaf 3077)) (.leaf 3083)) (.leaf 3211)) (.leaf 3205)))) (.node (.node (.node (.node (.node (.leaf 1414) (.leaf 1286)) (.leaf 1158)) (.leaf 1030)) (.leaf 902)) (.node (.node (.node (.node (.leaf 1291) (.leaf 1419)) (.leaf 907)) (.leaf 1035)) (.leaf 1163))))) (.node (.node (.node (.node (.leaf 1041) (.node (.leaf 2072) (.leaf 1175))) (.node (.node (.node (.node (.leaf 3210) (.leaf 3204)) (.leaf 3332)) (.leaf 3076)) (.leaf 3082))) (.node (.node (.leaf 1948) (.node (.node (.node (.node (.leaf 1156) (.leaf 1028)) (.leaf 1412)) (.leaf 900)) (.leaf 1284))) (.node (.leaf 1946) (.node (.node (.node (.node (.node (.node (.node (.leaf 1816) (.leaf 2057)) (.leaf 2185)) (.leaf 1935)) (.leaf 2187)) (.leaf 1929)) (.leaf 1931)) (.leaf 1933))))) (.node (.leaf 1169) (.node (.leaf 1297) (.leaf 1310))))) (.node (.node (.node (.leaf 1171) (.leaf 2449)) (.node (.leaf 2577) (.node (.leaf 2586) (.node (.node (.node (.node (.node (.node (.node (.leaf 2321) (.leaf 2961)) (.leaf 2837)) (.leaf 3458)) (.leaf 2970)) (.leaf 2846)) (.leaf 2833)) (.leaf 2842))))) (.node (.node (.leaf 1304) (.leaf 1299)) (.leaf 1176)))

theorem wits_ok :
    (candsFromU u6 trie1_lit).zipAll (checkExtraWitness 8 [1, 1] entryTree17) wits = true := by
  decide

theorem exclude_mem {p0 p1 : ℕ}
    (hp0 : u6.Mem p0) (hp1 : opts1Tree_lit.Mem p1)
    (hle : p0 ≤ p1) (hinter : interCount14 p0 p1 ≤ 1)
    (hdeg : maxColDegOK 8 [p0, p1] = true) :
    ∃ aut ∈ autList 8, ∃ ep ∈ epList [1, 1], ∃ M,
      (17, M) ∈ allEntries ∧
      M = combinedMasks 8 aut.2.2 (ep.map fun j => [p0, p1].getD j 0) := by
  have hq : (queryTrieBT (bitsOfPws pws14 p0) trie1_lit 1).Mem p1 := by
    rw [← trie1_eq]
    exact mem_queryTrieBT_of_interCount14 hp1 hinter
  have hinter_fast : interPop14Fast p0 p1 ≤ 1 := by
    rw [interPop14Fast_eq]; exact hinter
  have hfilt : ((queryTrieBT (bitsOfPws pws14 p0) trie1_lit 1).filter
      (fun p1 => decide (p0 ≤ p1) && decide (interPop14Fast p0 p1 ≤ 1) && maxColDegOK 8 [p0, p1])).Mem p1 :=
    BTree.mem_filter hq (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hle, hinter_fast⟩, hdeg⟩)
  have hm : (candsFromU u6 trie1_lit).Mem [p0, p1] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree17_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk6
