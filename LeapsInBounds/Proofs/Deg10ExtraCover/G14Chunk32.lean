module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk32

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 31962) (.leaf 48177)) (.node (.node (.leaf 43441) (.leaf 13252)) (.node (.node (.leaf 46660) (.leaf 40540)) (.node (.leaf 49329) (.node (.leaf 48689) (.leaf 49969)))))) (.node (.leaf 42161) (.node (.leaf 16216) (.leaf 1602)))) (.node (.node (.node (.leaf 25690) (.leaf 57649)) (.node (.leaf 56241) (.node (.node (.leaf 46788) (.node (.node (.leaf 58545) (.leaf 59057)) (.leaf 51889))) (.leaf 53425)))) (.node (.leaf 2754) (.leaf 42050)))) (.node (.node (.node (.node (.leaf 12844) (.node (.node (.node (.leaf 4954) (.leaf 12716)) (.node (.leaf 2247) (.node (.leaf 12588) (.leaf 3260)))) (.leaf 12460))) (.node (.leaf 1858) (.leaf 12332))) (.node (.node (.node (.node (.node (.leaf 10074) (.node (.leaf 62810) (.leaf 12740))) (.node (.leaf 60988) (.leaf 63660))) (.leaf 45892)) (.leaf 56280)) (.node (.node (.node (.node (.node (.leaf 4022) (.leaf 4918)) (.leaf 10038)) (.node (.leaf 17846) (.leaf 5201))) (.leaf 20534)) (.leaf 21046)))) (.node (.node (.node (.node (.node (.leaf 49750) (.leaf 58838)) (.node (.leaf 65475) (.node (.leaf 41543) (.leaf 2375)))) (.leaf 65298)) (.node (.leaf 2631) (.node (.node (.leaf 63158) (.node (.node (.node (.leaf 51670) (.leaf 62774)) (.node (.node (.leaf 61110) (.node (.leaf 41415) (.leaf 2119))) (.node (.leaf 64054) (.leaf 10321)))) (.node (.leaf 63414) (.leaf 63057)))) (.leaf 1986)))) (.node (.node (.node (.node (.leaf 53206) (.leaf 12996)) (.leaf 65603)) (.node (.leaf 46148) (.leaf 46412))) (.leaf 65426))))) (.node (.node (.leaf 2503) (.leaf 19281)) (.node (.node (.node (.leaf 57169) (.node (.node (.node (.leaf 54486) (.node (.leaf 9050) (.node (.leaf 60709) (.leaf 13124)))) (.node (.leaf 60965) (.node (.leaf 60837) (.leaf 17489)))) (.node (.leaf 46532) (.leaf 46284)))) (.node (.leaf 55384) (.leaf 61093))) (.node (.node (.leaf 84) (.node (.leaf 64564) (.leaf 19793))) (.leaf 46028))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 38966) (.node (.node (.leaf 39990) (.node (.leaf 24246) (.leaf 23350))) (.leaf 30902))) (.node (.leaf 28214) (.node (.leaf 33334) (.leaf 35126)))) (.node (.leaf 37558) (.leaf 39478))) (.node (.node (.leaf 25654) (.leaf 31926)) (.node (.node (.leaf 19288) (.leaf 2498)) (.leaf 40118)))) (.node (.node (.node (.leaf 41014) (.node (.leaf 24282) (.leaf 45494))) (.node (.leaf 47158) (.leaf 48438))) (.node (.leaf 2626) (.leaf 41794)))) (.node (.node (.node (.node (.leaf 51674) (.node (.leaf 23386) (.leaf 63930))) (.node (.leaf 1991) (.node (.leaf 63064) (.leaf 63418)))) (.node (.node (.leaf 61114) (.node (.leaf 2114) (.leaf 64058))) (.leaf 41410))) (.node (.node (.node (.node (.node (.node (.leaf 53210) (.leaf 13004)) (.leaf 30938)) (.node (.leaf 65431) (.node (.leaf 46404) (.leaf 46156)))) (.leaf 65554)) (.node (.leaf 45900) (.leaf 60980))) (.node (.node (.node (.node (.leaf 58842) (.leaf 49754)) (.node (.leaf 40026) (.leaf 65097))) (.leaf 65303)) (.node (.node (.leaf 65485) (.leaf 2370)) (.leaf 41538)))))) (.node (.node (.node (.node (.node (.node (.leaf 41895) (.leaf 41767)) (.node (.leaf 40154) (.leaf 41127))) (.node (.node (.leaf 21082) (.leaf 12356)) (.node (.leaf 41255) (.leaf 41639)))) (.node (.node (.leaf 42151) (.leaf 3010)) (.leaf 42306))) (.node (.node (.leaf 1831) (.leaf 1703)) (.leaf 2855))) (.node (.node (.leaf 45772) (.leaf 64547)) (.node (.leaf 21297) (.leaf 2865))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 58193) (.node (.leaf 57946) (.leaf 48474))) (.leaf 39514)) (.node (.leaf 20570) (.node (.leaf 65219) (.node (.leaf 64323) (.leaf 20817))))) (.node (.leaf 65357) (.leaf 41666))) (.node (.leaf 65175) (.leaf 65170))) (.leaf 12484)) (.node (.node (.leaf 57942) (.leaf 65347)) (.leaf 65229))))) (.node (.node (.node (.leaf 52792) (.node (.node (.node (.leaf 42055) (.leaf 2759)) (.leaf 14673)) (.node (.node (.leaf 46796) (.node (.node (.leaf 51896) (.node (.leaf 53432) (.leaf 59064))) (.leaf 58552))) (.leaf 58168)))) (.node (.node (.node (.leaf 43448) (.leaf 13260)) (.leaf 39002)) (.node (.node (.node (.leaf 42168) (.leaf 1607)) (.leaf 16209)) (.node (.node (.node (.leaf 40532) (.leaf 46668)) (.node (.leaf 49976) (.leaf 49336))) (.leaf 48696))))) (.node (.node (.node (.node (.leaf 14648) (.node (.node (.node (.leaf 5176) (.node (.leaf 10296) (.leaf 3284))) (.node (.node (.leaf 2872) (.leaf 1479)) (.node (.leaf 1336) (.leaf 21457)))) (.node (.leaf 21304) (.leaf 20792)))) (.node (.node (.leaf 2210) (.node (.leaf 2850) (.leaf 1442))) (.leaf 1698))) (.node (.node (.leaf 47194) (.leaf 37594)) (.node (.node (.node (.node (.leaf 17882) (.leaf 12612)) (.leaf 63684)) (.node (.leaf 64557) (.node (.leaf 64451) (.leaf 1361)))) (.node (.leaf 45764) (.leaf 64301))))) (.node (.node (.leaf 41890) (.node (.leaf 42146) (.leaf 3015))) (.leaf 41250))))

theorem wits_ok :
    (candsFromSlice slice32 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice32.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
    (hle12 : p1 ≤ p2)
    (h02 : interCount14 p0 p2 + 13 ≤ bitCount14 p0 + bitCount14 p2)
    (h12 : interCount14 p1 p2 + 13 ≤ bitCount14 p1 + bitCount14 p2)
    (hdeg : maxColDegOK 7 [p0, p1, p2] = true) :
    ∃ aut ∈ autList 7, ∃ ep ∈ epList [0, 0, 0], ∃ M,
      (14, M) ∈ allEntries ∧
      M = combinedMasks 7 aut.2.2 (ep.map fun j => [p0, p1, p2].getD j 0) := by
  have h02' : interPop14Fast p0 p2 + 13 ≤ pop14Fast p0 + pop14Fast p2 := by
    rw [interPop14Fast_eq, pop14Fast_eq, pop14Fast_eq]; exact h02
  have h12' : interPop14Fast p1 p2 + 13 ≤ pop14Fast p1 + pop14Fast p2 := by
    rw [interPop14Fast_eq, pop14Fast_eq, pop14Fast_eq]; exact h12
  have hfilt : (opts0Tree_lit.filter fun p2 =>
      decide (p1 ≤ p2) &&
      decide (interPop14Fast p0 p2 + 13 ≤ pop14Fast p0 + pop14Fast p2) &&
      decide (interPop14Fast p1 p2 + 13 ≤ pop14Fast p1 + pop14Fast p2) &&
      maxColDegOK 7 [p0, p1, p2]).Mem p2 :=
    BTree.mem_filter hp2 (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨hle12, h02'⟩, h12'⟩, hdeg⟩)
  have hm : (candsFromSlice slice32 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk32
