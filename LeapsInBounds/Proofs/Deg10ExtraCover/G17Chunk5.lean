module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G17Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk5

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G17
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.leaf 15) (.leaf 131)) (.leaf 3)) (.node (.node (.node (.leaf 2579) (.leaf 1939)) (.node (.node (.leaf 1538) (.leaf 1666)) (.leaf 1542))) (.node (.node (.leaf 655) (.leaf 779)) (.leaf 651)))) (.node (.node (.node (.node (.leaf 2588) (.node (.leaf 1173) (.node (.leaf 1308) (.leaf 1303)))) (.node (.node (.node (.node (.node (.leaf 3331) (.leaf 3081)) (.leaf 3209)) (.leaf 3203)) (.leaf 3075)) (.node (.node (.node (.node (.leaf 3202) (.leaf 3074)) (.leaf 3330)) (.leaf 3080)) (.leaf 3208)))) (.node (.node (.node (.node (.node (.node (.leaf 271) (.leaf 399)) (.leaf 388)) (.leaf 516)) (.leaf 260)) (.node (.node (.node (.node (.leaf 1417) (.leaf 905)) (.leaf 1033)) (.leaf 1161)) (.leaf 1289))) (.node (.node (.node (.node (.leaf 1026) (.leaf 1410)) (.leaf 898)) (.leaf 1282)) (.leaf 1154)))) (.node (.node (.leaf 2451) (.node (.leaf 2583) (.node (.node (.node (.node (.node (.node (.node (.leaf 2323) (.leaf 2963)) (.leaf 2844)) (.leaf 2839)) (.leaf 3456)) (.leaf 2968)) (.leaf 2840)) (.leaf 2835)))) (.leaf 1182)))) (.node (.node (.node (.node (.node (.leaf 1937) (.node (.node (.leaf 1306) (.leaf 1301)) (.leaf 1180))) (.node (.node (.node (.node (.leaf 3329) (.leaf 3087)) (.leaf 3215)) (.leaf 3201)) (.leaf 3073))) (.node (.node (.node (.node (.leaf 911) (.leaf 1039)) (.leaf 1423)) (.leaf 1167)) (.leaf 1295))) (.node (.node (.node (.leaf 1943) (.leaf 1178)) (.node (.leaf 2065) (.node (.leaf 2193) (.node (.node (.node (.node (.node (.node (.node (.leaf 1792) (.leaf 1922)) (.leaf 2178)) (.leaf 1924)) (.leaf 2176)) (.leaf 2048)) (.leaf 1926)) (.leaf 1920))))) (.leaf 1050))) (.node (.leaf 1052) (.node (.leaf 917) (.leaf 924))))

theorem wits_ok :
    (candsFromU u5 trie1_lit).zipAll (checkExtraWitness 8 [1, 1] entryTree17) wits = true := by
  decide

theorem exclude_mem {p0 p1 : ℕ}
    (hp0 : u5.Mem p0) (hp1 : opts1Tree_lit.Mem p1)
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
  have hm : (candsFromU u5 trie1_lit).Mem [p0, p1] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree17_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G17Chunk5
