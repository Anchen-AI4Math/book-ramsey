module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk10

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 42417) (.leaf 14532)) (.leaf 46881)) (.node (.leaf 55473) (.node (.leaf 55451) (.leaf 50993)))) (.node (.node (.leaf 55866) (.node (.node (.node (.node (.leaf 54539) (.leaf 30153)) (.node (.node (.leaf 9818) (.node (.leaf 54027) (.leaf 14020))) (.node (.node (.leaf 54411) (.leaf 50908)) (.node (.leaf 53899) (.node (.leaf 53771) (.leaf 53643)))))) (.node (.leaf 54155) (.node (.leaf 54283) (.node (.leaf 36184) (.leaf 24642))))) (.node (.node (.leaf 16694) (.node (.node (.node (.leaf 3802) (.leaf 5302)) (.leaf 10422)) (.node (.node (.leaf 18102) (.leaf 18614)) (.leaf 4305)))) (.leaf 20150)))) (.node (.node (.leaf 43194) (.leaf 21959)) (.node (.node (.node (.leaf 53387) (.leaf 53259)) (.node (.node (.leaf 53590) (.leaf 14276)) (.node (.leaf 53131) (.leaf 52875)))) (.leaf 53003))))) (.node (.node (.node (.node (.leaf 42074) (.node (.node (.node (.node (.leaf 2778) (.leaf 14660)) (.leaf 58523)) (.node (.leaf 57627) (.leaf 57115))) (.node (.leaf 56219) (.leaf 55323)))) (.leaf 25666)) (.node (.node (.node (.leaf 56603) (.leaf 50778)) (.node (.node (.node (.node (.leaf 22106) (.leaf 13380)) (.leaf 54967)) (.node (.leaf 52407) (.leaf 51127))) (.leaf 54199))) (.leaf 25794))) (.node (.node (.node (.node (.leaf 43177) (.leaf 16470)) (.node (.node (.node (.node (.leaf 42537) (.leaf 42409)) (.leaf 14788)) (.node (.leaf 43433) (.leaf 43049))) (.node (.leaf 42921) (.leaf 42793)))) (.leaf 43305)) (.node (.node (.leaf 29737) (.leaf 30633)) (.leaf 30377))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 39094) (.node (.leaf 24374) (.leaf 31030))) (.node (.leaf 36534) (.leaf 30025))) (.node (.leaf 37686) (.node (.leaf 37174) (.leaf 38070)))) (.node (.node (.leaf 25782) (.leaf 32054)) (.node (.node (.leaf 38488) (.leaf 25282)) (.leaf 28497)))) (.node (.node (.node (.leaf 40794) (.leaf 29897)) (.node (.leaf 47414) (.leaf 47926))) (.leaf 25410))) (.node (.node (.node (.node (.leaf 51418) (.node (.node (.leaf 59275) (.leaf 56791)) (.leaf 29641))) (.node (.leaf 16983) (.node (.leaf 55707) (.leaf 54811)))) (.node (.node (.leaf 59147) (.leaf 36823)) (.leaf 25026))) (.node (.node (.node (.node (.node (.leaf 52954) (.node (.leaf 59019) (.leaf 58891))) (.node (.leaf 58763) (.leaf 56524))) (.leaf 58635)) (.node (.node (.leaf 58379) (.leaf 56396)) (.leaf 58251))) (.node (.node (.node (.node (.leaf 56475) (.leaf 49498)) (.node (.node (.leaf 58123) (.leaf 57995)) (.leaf 29513))) (.leaf 57867)) (.node (.leaf 57739) (.leaf 25154)))))) (.node (.node (.node (.node (.node (.node (.leaf 50599) (.leaf 50138)) (.leaf 30537)) (.node (.leaf 20954) (.leaf 13508))) (.leaf 25922)) (.leaf 13636)) (.node (.node (.node (.node (.node (.node (.leaf 56347) (.leaf 17622)) (.leaf 48986)) (.leaf 57483)) (.node (.leaf 57302) (.node (.leaf 55579) (.leaf 54683)))) (.leaf 57355)) (.node (.node (.leaf 56971) (.leaf 57227)) (.leaf 56843))))) (.node (.node (.node (.leaf 56075) (.leaf 55819)) (.leaf 55947)) (.node (.node (.leaf 55179) (.leaf 13892)) (.leaf 55051))))) (.node (.node (.node (.leaf 56632) (.node (.node (.node (.leaf 56652) (.node (.leaf 50759) (.leaf 22087))) (.node (.leaf 56731) (.leaf 13393))) (.node (.leaf 51256) (.leaf 54939)))) (.node (.node (.leaf 43064) (.node (.leaf 46776) (.leaf 44728))) (.node (.node (.node (.node (.leaf 41912) (.leaf 50616)) (.leaf 12119)) (.node (.leaf 50232) (.leaf 14929))) (.leaf 48824)))) (.node (.node (.node (.node (.leaf 40359) (.leaf 40231)) (.leaf 29367)) (.node (.node (.node (.node (.leaf 20058) (.leaf 13764)) (.leaf 34231)) (.node (.leaf 27319) (.leaf 22839))) (.leaf 33079))) (.node (.node (.node (.node (.leaf 30648) (.leaf 19414)) (.node (.node (.node (.leaf 31800) (.leaf 25528)) (.node (.leaf 40376) (.leaf 6615))) (.node (.leaf 23096) (.leaf 39608)))) (.node (.node (.leaf 25506) (.leaf 24866)) (.leaf 24482))) (.node (.node (.leaf 24881) (.leaf 31153)) (.node (.node (.leaf 29745) (.node (.node (.leaf 19162) (.leaf 14404)) (.leaf 35249))) (.node (.leaf 36385) (.leaf 22321)))))))

theorem wits_ok :
    (candsFromSlice slice10 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice10.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice10 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk10
