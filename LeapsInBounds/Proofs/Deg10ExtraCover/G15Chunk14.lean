module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk14

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G15
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 9626) (.leaf 9238)) (.node (.node (.node (.leaf 10010) (.node (.leaf 9494) (.leaf 9370))) (.leaf 9750)) (.leaf 10138))) (.node (.node (.node (.node (.leaf 9754) (.node (.leaf 9366) (.leaf 9242))) (.leaf 9622)) (.leaf 9882)) (.node (.leaf 9498) (.leaf 10006)))) (.node (.leaf 9878) (.leaf 10134))) (.node (.node (.node (.leaf 22) (.node (.leaf 406) (.node (.leaf 662) (.leaf 1174)))) (.node (.leaf 150) (.leaf 918))) (.node (.node (.node (.node (.leaf 790) (.node (.leaf 278) (.leaf 1046))) (.leaf 534)) (.leaf 1302)) (.leaf 1430)))) (.node (.node (.node (.node (.node (.leaf 2966) (.leaf 1558)) (.node (.node (.node (.leaf 3478) (.leaf 1814)) (.node (.leaf 2198) (.leaf 2326))) (.node (.leaf 3222) (.leaf 3350)))) (.node (.node (.node (.node (.leaf 3094) (.leaf 1686)) (.node (.leaf 1942) (.leaf 2070))) (.node (.leaf 2710) (.leaf 2838))) (.leaf 2582))) (.leaf 2454)) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 18326) (.node (.leaf 19734) (.leaf 18582))) (.node (.node (.leaf 18454) (.leaf 18838)) (.node (.leaf 19094) (.leaf 19862)))) (.node (.leaf 18710) (.leaf 19478))) (.node (.node (.leaf 19350) (.leaf 18966)) (.node (.leaf 19222) (.leaf 19606)))) (.node (.node (.node (.leaf 8982) (.node (.node (.leaf 7830) (.leaf 7958)) (.leaf 9110))) (.node (.node (.node (.node (.leaf 7574) (.leaf 7702)) (.leaf 8598)) (.leaf 8726)) (.node (.leaf 8214) (.leaf 8342)))) (.node (.node (.leaf 8086) (.leaf 8854)) (.leaf 8470)))) (.node (.node (.node (.node (.leaf 6166) (.leaf 6678)) (.node (.leaf 6294) (.leaf 6806))) (.node (.leaf 7318) (.node (.leaf 6422) (.leaf 6934)))) (.node (.node (.node (.leaf 7446) (.leaf 7062)) (.leaf 6550)) (.leaf 7190)))) (.node (.node (.node (.node (.leaf 6684) (.leaf 6172)) (.node (.leaf 6556) (.node (.leaf 7452) (.leaf 7068)))) (.node (.node (.node (.leaf 7324) (.leaf 6940)) (.leaf 6428)) (.leaf 7196))) (.node (.leaf 6812) (.leaf 6300)))) (.node (.node (.node (.leaf 8988) (.node (.leaf 8092) (.leaf 8860))) (.node (.node (.node (.node (.leaf 7580) (.leaf 8732)) (.leaf 7708)) (.leaf 8604)) (.leaf 8476))) (.node (.node (.node (.leaf 7836) (.leaf 7964)) (.leaf 9116)) (.node (.leaf 8348) (.leaf 8220))))) (.node (.node (.node (.node (.leaf 18332) (.node (.leaf 18588) (.leaf 19740))) (.node (.node (.node (.leaf 19356) (.leaf 18972)) (.leaf 19612)) (.leaf 19228))) (.node (.leaf 19484) (.leaf 18716))) (.node (.node (.node (.leaf 18844) (.leaf 18460)) (.leaf 19868)) (.leaf 19100)))) (.node (.node (.node (.node (.node (.leaf 22300) (.node (.node (.leaf 22294) (.leaf 22422)) (.leaf 22806))) (.node (.node (.leaf 22550) (.leaf 22428)) (.leaf 22940))) (.node (.leaf 22934) (.leaf 22812))) (.node (.leaf 22678) (.leaf 23062))) (.node (.leaf 23068) (.leaf 22684)))))) (.node (.node (.node (.node (.node (.node (.leaf 13334) (.leaf 11670)) (.node (.leaf 13462) (.leaf 11798))) (.node (.node (.leaf 12182) (.leaf 12694)) (.node (.leaf 12310) (.leaf 12950)))) (.node (.leaf 11926) (.leaf 12438))) (.node (.node (.node (.leaf 13206) (.node (.leaf 12054) (.leaf 12566))) (.leaf 12822)) (.leaf 13078))) (.node (.node (.node (.node (.node (.leaf 14746) (.leaf 14234)) (.node (.leaf 14618) (.leaf 14106))) (.node (.node (.leaf 14490) (.leaf 13978)) (.node (.leaf 13850) (.leaf 15258)))) (.node (.node (.node (.leaf 14874) (.node (.leaf 14362) (.leaf 13722))) (.node (.leaf 13594) (.leaf 15130))) (.leaf 15002))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 16790) (.node (.node (.leaf 17174) (.leaf 17302)) (.node (.leaf 18070) (.leaf 18198)))) (.node (.node (.node (.node (.leaf 16918) (.leaf 17046)) (.node (.leaf 17558) (.leaf 17686))) (.leaf 17814)) (.leaf 17430))) (.leaf 17942)) (.node (.node (.node (.leaf 16026) (.node (.leaf 15898) (.leaf 16410))) (.node (.leaf 15770) (.leaf 16282))) (.node (.node (.node (.leaf 15386) (.leaf 15642)) (.node (.node (.leaf 15514) (.leaf 16538)) (.leaf 16154))) (.leaf 16666)))) (.node (.node (.node (.leaf 15766) (.node (.leaf 15382) (.leaf 16662))) (.node (.leaf 15894) (.node (.node (.leaf 15510) (.leaf 16150)) (.leaf 16534)))) (.node (.node (.node (.leaf 16022) (.leaf 15638)) (.leaf 16278)) (.leaf 16406)))) (.node (.node (.node (.leaf 21888) (.node (.leaf 21641) (.leaf 21769))) (.node (.node (.leaf 21760) (.leaf 21897)) (.leaf 22025))) (.node (.node (.leaf 21632) (.leaf 22144)) (.leaf 22016)))) (.node (.node (.node (.leaf 17050) (.node (.leaf 17434) (.leaf 16922))) (.node (.node (.node (.node (.leaf 17306) (.leaf 16794)) (.leaf 17946)) (.leaf 17818)) (.leaf 17178))) (.node (.node (.leaf 17690) (.leaf 17562)) (.node (.leaf 18202) (.leaf 18074))))) (.node (.node (.node (.node (.leaf 21385) (.leaf 20617)) (.node (.node (.leaf 20361) (.node (.leaf 20105) (.leaf 19977))) (.node (.leaf 20489) (.leaf 20233)))) (.node (.leaf 21129) (.leaf 20745))) (.node (.node (.leaf 21513) (.node (.leaf 21257) (.leaf 21001))) (.leaf 20873)))) (.node (.node (.node (.node (.node (.leaf 20352) (.node (.leaf 21376) (.node (.leaf 19968) (.leaf 20608)))) (.node (.node (.leaf 21504) (.leaf 20864)) (.node (.leaf 20992) (.leaf 21248)))) (.node (.leaf 20736) (.leaf 21120))) (.leaf 20096)) (.node (.leaf 20224) (.leaf 20480))))))

theorem wits_ok :
    (candsFromU u14 trie1_lit opts0Tree_lit).zipAll (checkExtraWitness 7 [1, 1, 0] entryTree15) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp0 : u14.Mem p0) (hp1 : opts1Tree_lit.Mem p1) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromU u14 trie1_lit opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt1 (BTree.mem_flatMap hfilt2 rfl))
  exact witness_of_zipAll_tree entryTree15_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk14
