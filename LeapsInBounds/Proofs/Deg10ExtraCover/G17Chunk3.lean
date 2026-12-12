module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G17Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk3

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G17
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.leaf 2582) (.leaf 2820)) (.node (.node (.node (.node (.node (.leaf 2944) (.node (.leaf 657) (.leaf 280))) (.leaf 2715)) (.node (.leaf 273) (.leaf 664))) (.node (.leaf 2591) (.node (.leaf 2706) (.node (.node (.node (.node (.node (.node (.node (.leaf 2322) (.leaf 2971)) (.leaf 2847)) (.leaf 2834)) (.leaf 2962)) (.leaf 2843)) (.leaf 2838)) (.leaf 3459))))) (.node (.leaf 2825) (.node (.leaf 2953) (.node (.leaf 3473) (.node (.node (.node (.node (.node (.node (.node (.leaf 2304) (.leaf 2573)) (.leaf 2697)) (.leaf 2564)) (.leaf 2688)) (.leaf 2569)) (.leaf 2560)) (.leaf 2432))))))) (.node (.node (.leaf 401) (.leaf 1431)) (.node (.node (.leaf 412) (.leaf 1438)) (.node (.leaf 661) (.leaf 284))))) (.node (.leaf 277) (.leaf 668))) (.node (.leaf 1054) (.node (.node (.leaf 919) (.leaf 926)) (.leaf 1047)))

theorem wits_ok :
    (candsFromU u3 trie1_lit).zipAll (checkExtraWitness 8 [1, 1] entryTree17) wits = true := by
  decide

theorem exclude_mem {p0 p1 : ℕ}
    (hp0 : u3.Mem p0) (hp1 : opts1Tree_lit.Mem p1)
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
  have hm : (candsFromU u3 trie1_lit).Mem [p0, p1] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree17_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk3
