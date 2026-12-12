module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk7

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 14728) (.leaf 14216)) (.node (.node (.node (.node (.node (.leaf 2266) (.leaf 3224)) (.node (.leaf 24) (.leaf 13064))) (.leaf 12936)) (.node (.node (.leaf 6536) (.leaf 6408)) (.node (.node (.leaf 4120) (.node (.leaf 1432) (.leaf 4183))) (.leaf 11016)))) (.node (.node (.leaf 3140) (.leaf 2968)) (.leaf 3780)))) (.node (.node (.node (.node (.leaf 5384) (.leaf 5256)) (.node (.node (.node (.leaf 6936) (.leaf 5528)) (.node (.leaf 10504) (.leaf 10376))) (.leaf 9480))) (.node (.leaf 3524) (.node (.leaf 648) (.node (.node (.leaf 6808) (.leaf 9224)) (.leaf 7960))))) (.node (.leaf 7832) (.leaf 2328)))) (.leaf 9090)) (.node (.node (.node (.node (.node (.node (.leaf 25050) (.leaf 29651)) (.leaf 55729)) (.node (.leaf 55610) (.node (.leaf 42810) (.leaf 8775)))) (.node (.node (.node (.node (.leaf 41434) (.node (.node (.node (.leaf 2138) (.leaf 10308)) (.leaf 63044)) (.node (.leaf 63890) (.leaf 60759)))) (.leaf 23362)) (.node (.leaf 36409) (.leaf 39593))) (.node (.node (.node (.leaf 30394) (.leaf 8647)) (.node (.leaf 35770) (.leaf 18897))) (.node (.node (.node (.leaf 33059) (.leaf 5588)) (.leaf 24499)) (.node (.leaf 54179) (.leaf 9796)))))) (.node (.node (.leaf 14010) (.node (.node (.node (.leaf 59572) (.leaf 54083)) (.leaf 54732)) (.leaf 59922))) (.node (.leaf 8231) (.node (.node (.leaf 60215) (.leaf 55622)) (.leaf 59410))))) (.node (.leaf 23074) (.leaf 22306)))) (.node (.node (.node (.leaf 42682) (.node (.node (.leaf 38569) (.leaf 38697)) (.node (.node (.leaf 30266) (.node (.leaf 35642) (.leaf 449))) (.node (.node (.leaf 5972) (.leaf 24755)) (.node (.leaf 11476) (.leaf 41139)))))) (.node (.node (.node (.leaf 15418) (.node (.node (.leaf 60084) (.node (.leaf 22612) (.leaf 45251))) (.leaf 52172))) (.node (.node (.leaf 26452) (.node (.leaf 60599) (.leaf 33620))) (.node (.leaf 545) (.leaf 673)))) (.node (.leaf 64913) (.leaf 65041)))) (.node (.leaf 26786) (.node (.leaf 26146) (.leaf 26914))))) (.node (.node (.node (.node (.node (.leaf 64029) (.node (.node (.node (.leaf 2010) (.leaf 63389)) (.leaf 63133)) (.node (.leaf 62749) (.leaf 60753)))) (.node (.node (.leaf 56778) (.leaf 36810)) (.node (.node (.node (.leaf 16970) (.leaf 54839)) (.leaf 52279)) (.leaf 54071)))) (.node (.node (.leaf 35241) (.leaf 36137)) (.leaf 35753))) (.node (.node (.node (.node (.leaf 30138) (.leaf 21575)) (.leaf 8385)) (.node (.node (.node (.leaf 63645) (.leaf 53964)) (.leaf 8513)) (.leaf 62365))) (.node (.node (.leaf 34211) (.leaf 24627)) (.leaf 54947)))) (.node (.node (.node (.node (.node (.leaf 35401) (.node (.node (.leaf 23770) (.leaf 45110)) (.node (.leaf 34115) (.leaf 48806)))) (.leaf 47030)) (.node (.leaf 13882) (.node (.node (.node (.leaf 59828) (.leaf 54851)) (.leaf 53836)) (.leaf 60340)))) (.node (.node (.leaf 50215) (.node (.leaf 35913) (.node (.node (.leaf 36682) (.leaf 45239)) (.leaf 23507)))) (.leaf 16842))) (.node (.node (.node (.leaf 62136) (.leaf 53708)) (.leaf 61981)) (.node (.leaf 61233) (.leaf 61853)))))

theorem wits_ok :
    (candsFromSlice slice7 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice7.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice7 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk7
