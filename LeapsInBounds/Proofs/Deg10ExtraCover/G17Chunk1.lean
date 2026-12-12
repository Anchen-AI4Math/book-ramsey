module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G17Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk1

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G17
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 270) (.leaf 398)) (.leaf 387)) (.leaf 515)) (.leaf 259)) (.node (.leaf 2587) (.node (.leaf 2829) (.node (.node (.leaf 647) (.leaf 771)) (.leaf 643))))) (.node (.leaf 1416) (.node (.leaf 2707) (.leaf 2689)))) (.node (.leaf 1409) (.node (.node (.leaf 2195) (.node (.leaf 1434) (.leaf 408))) (.leaf 2184)))

theorem wits_ok :
    (candsFromU u1 trie1_lit).zipAll (checkExtraWitness 8 [1, 1] entryTree17) wits = true := by
  decide

theorem exclude_mem {p0 p1 : ℕ}
    (hp0 : u1.Mem p0) (hp1 : opts1Tree_lit.Mem p1)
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
  have hm : (candsFromU u1 trie1_lit).Mem [p0, p1] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree17_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk1
