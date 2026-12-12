module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk23

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 31194) (.leaf 40260)) (.node (.node (.leaf 43185) (.leaf 21956)) (.node (.node (.leaf 50097) (.leaf 40753)) (.node (.leaf 48945) (.leaf 49457))))) (.node (.leaf 50737) (.leaf 42033))) (.node (.node (.node (.node (.leaf 24922) (.leaf 40388)) (.node (.leaf 30675) (.leaf 43091))) (.node (.leaf 55857) (.node (.node (.leaf 50628) (.node (.node (.leaf 56320) (.leaf 56448)) (.leaf 51377))) (.leaf 52913)))) (.node (.leaf 56576) (.leaf 43202)))) (.node (.node (.leaf 55482) (.node (.node (.node (.leaf 20156) (.leaf 19388)) (.node (.node (.node (.leaf 4314) (.leaf 18620)) (.node (.leaf 5308) (.node (.node (.leaf 18108) (.leaf 10428)) (.leaf 3793)))) (.leaf 17596))) (.node (.leaf 16700) (.leaf 16444)))) (.node (.node (.node (.leaf 52992) (.node (.leaf 52864) (.node (.node (.leaf 53120) (.leaf 53504)) (.leaf 14279)))) (.node (.leaf 53248) (.leaf 53376))) (.node (.node (.leaf 42426) (.leaf 14535)) (.node (.node (.node (.node (.leaf 54272) (.leaf 24649)) (.node (.leaf 36179) (.leaf 54144))) (.node (.node (.node (.leaf 50902) (.leaf 53632)) (.node (.node (.leaf 54400) (.leaf 14023)) (.node (.leaf 53888) (.leaf 9809)))) (.node (.leaf 53760) (.leaf 54016)))) (.node (.leaf 54528) (.leaf 30146))))))) (.node (.node (.node (.node (.leaf 24873) (.leaf 25513)) (.node (.node (.leaf 25897) (.leaf 25385)) (.node (.leaf 25129) (.leaf 25001)))) (.node (.leaf 25769) (.leaf 25641))) (.node (.node (.node (.leaf 29754) (.leaf 14407)) (.node (.leaf 35258) (.leaf 19153))) (.node (.node (.node (.node (.node (.leaf 40371) (.leaf 6612)) (.leaf 25523)) (.leaf 31795)) (.node (.node (.node (.leaf 50611) (.leaf 12116)) (.leaf 41907)) (.node (.leaf 44723) (.leaf 46771)))) (.node (.node (.node (.leaf 56646) (.leaf 22084)) (.leaf 50756)) (.leaf 56627)))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 24380) (.node (.leaf 31036) (.leaf 39100))) (.node (.leaf 25289) (.node (.leaf 28506) (.node (.node (.leaf 38483) (.leaf 32060)) (.leaf 25788))))) (.node (.node (.leaf 38076) (.leaf 37692)) (.leaf 37180))) (.node (.leaf 30018) (.leaf 36540))) (.node (.node (.node (.node (.node (.node (.leaf 50816) (.node (.leaf 50944) (.leaf 9308))) (.node (.leaf 51456) (.node (.node (.leaf 33498) (.leaf 36052)) (.node (.leaf 36947) (.leaf 51072))))) (.node (.leaf 51328) (.leaf 51584))) (.node (.leaf 51712) (.node (.leaf 51200) (.leaf 51840)))) (.node (.node (.leaf 14906) (.leaf 13370)) (.node (.node (.node (.node (.node (.leaf 45393) (.leaf 51968)) (.node (.node (.leaf 52480) (.leaf 24777)) (.node (.leaf 26202) (.node (.node (.leaf 38611) (.leaf 48083)) (.leaf 52352))))) (.node (.leaf 14151) (.node (.leaf 52096) (.leaf 52224)))) (.node (.node (.leaf 52608) (.leaf 30274)) (.node (.leaf 52736) (.leaf 42690)))) (.node (.node (.node (.leaf 51034) (.node (.node (.leaf 55040) (.leaf 24521)) (.node (.leaf 22362) (.node (.node (.leaf 39635) (.leaf 48851)) (.leaf 54912))))) (.node (.leaf 13895) (.node (.leaf 54656) (.leaf 54784)))) (.node (.node (.leaf 55168) (.leaf 30402)) (.node (.leaf 55296) (.leaf 42818))))))) (.node (.node (.node (.leaf 56832) (.node (.leaf 22868) (.node (.leaf 50259) (.leaf 56704)))) (.node (.leaf 57216) (.leaf 47964))) (.node (.leaf 56960) (.node (.leaf 51156) (.leaf 57088)))))) (.node (.node (.node (.leaf 13735) (.node (.leaf 13607) (.leaf 13479))) (.node (.leaf 13351) (.leaf 14631))) (.node (.node (.node (.node (.leaf 27348) (.leaf 47452)) (.node (.leaf 52436) (.leaf 57600))) (.node (.node (.node (.node (.node (.leaf 55424) (.leaf 46922)) (.node (.leaf 55936) (.node (.node (.leaf 36426) (.leaf 33108)) (.node (.leaf 23123) (.leaf 51283))))) (.node (.leaf 55808) (.node (.leaf 55552) (.leaf 55680)))) (.node (.leaf 56064) (.node (.node (.leaf 54228) (.leaf 56192)) (.leaf 42946)))) (.node (.node (.node (.leaf 58240) (.leaf 34260)) (.leaf 56390)) (.node (.leaf 58368) (.node (.leaf 54996) (.leaf 58496)))))) (.node (.node (.leaf 20017) (.leaf 20913)) (.node (.leaf 22065) (.leaf 2737)))))) (.node (.node (.node (.node (.node (.leaf 57344) (.leaf 57308)) (.leaf 57472)) (.node (.node (.leaf 57728) (.leaf 57856)) (.node (.leaf 57984) (.leaf 58112)))) (.node (.node (.node (.leaf 59136) (.leaf 36820)) (.leaf 16980)) (.node (.leaf 59264) (.leaf 56788)))) (.node (.node (.leaf 58624) (.node (.leaf 56518) (.leaf 58752))) (.node (.leaf 58880) (.leaf 59008)))))) (.node (.node (.leaf 29396) (.node (.node (.leaf 30626) (.leaf 29730)) (.node (.node (.leaf 30498) (.leaf 29858)) (.node (.leaf 29474) (.leaf 29602))))) (.node (.leaf 43298) (.node (.node (.leaf 43042) (.node (.node (.leaf 43426) (.leaf 42402)) (.leaf 14791))) (.leaf 42530))))

theorem wits_ok :
    (candsFromSlice slice23 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice23.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice23 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk23
