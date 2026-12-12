module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk25

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf 55994) (.node (.node (.leaf 7724) (.node (.node (.node (.leaf 4826) (.leaf 7596)) (.node (.leaf 7468) (.leaf 6956))) (.leaf 7340))) (.node (.leaf 7234) (.leaf 7084)))) (.node (.node (.node (.leaf 37972) (.node (.node (.node (.leaf 9946) (.node (.leaf 62124) (.leaf 18388))) (.node (.leaf 62380) (.node (.leaf 60355) (.leaf 61996)))) (.leaf 47700))) (.node (.leaf 56152) (.leaf 57428))) (.node (.node (.node (.node (.node (.leaf 3930) (.leaf 5046)) (.leaf 10166)) (.node (.leaf 17974) (.leaf 18486))) (.leaf 20662)) (.leaf 21174)))) (.node (.node (.node (.leaf 49878) (.leaf 58966)) (.node (.node (.leaf 63286) (.node (.node (.node (.leaf 51798) (.leaf 62902)) (.leaf 64182)) (.node (.leaf 63542) (.leaf 59585)))) (.leaf 7362))) (.node (.node (.leaf 39380) (.node (.node (.leaf 53334) (.leaf 20436)) (.node (.leaf 48340) (.leaf 44364)))) (.leaf 57812)))) (.node (.node (.leaf 36282) (.node (.node (.node (.node (.leaf 52694) (.node (.leaf 1114) (.leaf 63828))) (.node (.leaf 64835) (.leaf 62663))) (.node (.leaf 63320) (.leaf 60097))) (.node (.leaf 7746) (.leaf 43970)))) (.node (.node (.node (.node (.node (.node (.leaf 54614) (.node (.leaf 8922) (.node (.leaf 61221) (.leaf 21716)))) (.node (.leaf 61349) (.node (.leaf 60483) (.leaf 61477)))) (.node (.leaf 50388) (.leaf 44236))) (.node (.leaf 55256) (.leaf 59220))) (.node (.node (.leaf 1108) (.leaf 62535)) (.leaf 43980))) (.node (.node (.node (.leaf 59226) (.leaf 50394)) (.node (.node (.leaf 55254) (.node (.node (.leaf 21722) (.leaf 8916)) (.leaf 61225))) (.node (.leaf 61737) (.leaf 61609)))) (.leaf 44226))))) (.node (.node (.node (.node (.node (.node (.leaf 40922) (.node (.node (.leaf 24154) (.leaf 38868)) (.leaf 45622))) (.node (.node (.leaf 47286) (.leaf 47798)) (.leaf 48566))) (.node (.node (.leaf 43318) (.leaf 8130)) (.leaf 44610))) (.node (.node (.node (.node (.leaf 51546) (.node (.leaf 23258) (.leaf 63802))) (.node (.leaf 62936) (.leaf 59841))) (.node (.leaf 7618) (.leaf 43842))) (.node (.node (.node (.node (.node (.node (.leaf 53082) (.leaf 7884)) (.node (.leaf 30810) (.node (.leaf 64965) (.leaf 39892)))) (.node (.leaf 49620) (.leaf 44108))) (.leaf 58708)) (.node (.node (.leaf 23252) (.leaf 43852)) (.leaf 51540))) (.node (.node (.node (.leaf 58714) (.leaf 49626)) (.node (.node (.leaf 39898) (.leaf 30804)) (.leaf 64969))) (.node (.node (.leaf 53076) (.leaf 7874)) (.leaf 44098)))))) (.node (.node (.node (.leaf 27476) (.leaf 43724)) (.leaf 52564)) (.node (.node (.node (.node (.node (.node (.leaf 58330) (.leaf 17366)) (.leaf 49114)) (.node (.node (.leaf 39770) (.leaf 33236)) (.leaf 60579))) (.node (.leaf 57046) (.node (.leaf 60195) (.leaf 59969)))) (.node (.node (.leaf 54356) (.leaf 8002)) (.leaf 44482))) (.node (.node (.leaf 34388) (.leaf 57558)) (.leaf 55124))))) (.node (.node (.node (.node (.node (.node (.leaf 57818) (.leaf 48346)) (.leaf 39386)) (.node (.leaf 20442) (.leaf 64707))) (.leaf 44354)) (.node (.node (.leaf 37076) (.leaf 17236)) (.leaf 56916))) (.leaf 58070)))) (.node (.node (.node (.node (.leaf 52664) (.leaf 54584)) (.node (.leaf 59320) (.node (.node (.leaf 44748) (.node (.node (.leaf 51768) (.node (.leaf 53304) (.leaf 58936))) (.leaf 58424))) (.leaf 58040)))) (.node (.node (.node (.leaf 43320) (.leaf 8140)) (.node (.leaf 38874) (.node (.leaf 45624) (.leaf 24148)))) (.node (.leaf 50488) (.node (.node (.node (.leaf 40916) (.leaf 44620)) (.node (.leaf 49848) (.leaf 49208))) (.leaf 48568))))) (.node (.node (.node (.node (.node (.node (.leaf 5048) (.node (.leaf 10168) (.leaf 3924))) (.node (.leaf 1208) (.node (.leaf 9144) (.leaf 21816)))) (.node (.leaf 21176) (.leaf 20664))) (.node (.node (.leaf 4820) (.leaf 6818)) (.leaf 7074))) (.node (.node (.node (.leaf 57434) (.leaf 47706)) (.leaf 37978)) (.node (.node (.leaf 56150) (.node (.node (.leaf 18394) (.leaf 9940)) (.leaf 62114))) (.node (.leaf 62242) (.leaf 61858))))) (.node (.node (.leaf 44706) (.leaf 43554)) (.node (.node (.leaf 56922) (.node (.leaf 37082) (.leaf 60077))) (.node (.node (.node (.node (.leaf 49238) (.leaf 58454)) (.node (.leaf 17242) (.leaf 59821))) (.leaf 59693)) (.node (.leaf 59565) (.leaf 59457)))))))

theorem wits_ok :
    (candsFromSlice slice25 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice25.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice25 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk25
