module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G17Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk7

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G17
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf 1664) (.leaf 1540)) (.leaf 1536)) (.node (.node (.node (.node (.node (.leaf 3328) (.leaf 3086)) (.leaf 3214)) (.leaf 3200)) (.leaf 3072)) (.leaf 2581))) (.node (.node (.node (.node (.node (.leaf 1408) (.leaf 1280)) (.leaf 1152)) (.leaf 1024)) (.leaf 896)) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 129)) (.leaf 1)) (.leaf 513)) (.node (.node (.node (.leaf 777) (.leaf 649)) (.leaf 653)) (.leaf 769))) (.node (.node (.node (.node (.leaf 386) (.leaf 514)) (.leaf 258)) (.leaf 269)) (.leaf 397))))) (.node (.node (.node (.node (.leaf 1941) (.leaf 1048)) (.node (.leaf 915) (.leaf 922))) (.node (.node (.node (.node (.leaf 3335) (.leaf 3207)) (.leaf 3079)) (.leaf 3085)) (.leaf 3213))) (.node (.node (.node (.node (.leaf 1421) (.leaf 1165)) (.leaf 1293)) (.leaf 909)) (.leaf 1037)))) (.node (.leaf 1045) (.leaf 2434))

theorem wits_ok :
    (candsFromU u7 trie1_lit).zipAll (checkExtraWitness 8 [1, 1] entryTree17) wits = true := by
  decide

theorem exclude_mem {p0 p1 : ℕ}
    (hp0 : u7.Mem p0) (hp1 : opts1Tree_lit.Mem p1)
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
  have hm : (candsFromU u7 trie1_lit).Mem [p0, p1] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree17_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk7
