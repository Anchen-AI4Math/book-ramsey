module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk1

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 43681) (.node (.leaf 43937) (.leaf 43809))) (.node (.leaf 44193) (.node (.leaf 44065) (.leaf 44321)))) (.leaf 44449)) (.node (.node (.node (.node (.leaf 37081) (.leaf 17241)) (.node (.leaf 59948) (.node (.leaf 60076) (.node (.leaf 59820) (.leaf 59564))))) (.leaf 59692)) (.node (.node (.leaf 58071) (.node (.leaf 48599) (.leaf 20695))) (.node (.node (.node (.leaf 57559) (.leaf 34393)) (.node (.leaf 62502) (.node (.leaf 36307) (.leaf 56019)))) (.node (.node (.leaf 61636) (.node (.node (.leaf 47831) (.leaf 18519)) (.node (.leaf 62630) (.leaf 6977)))) (.node (.leaf 61512) (.leaf 62017))))))) (.node (.node (.node (.node (.leaf 55223) (.node (.leaf 52663) (.leaf 51767))) (.node (.node (.leaf 54583) (.leaf 53303)) (.leaf 58935))) (.node (.node (.node (.node (.node (.leaf 50361) (.node (.leaf 49593) (.leaf 48313))) (.leaf 47673)) (.leaf 49081)) (.node (.leaf 39353) (.leaf 37945))) (.node (.leaf 1081) (.node (.node (.leaf 8889) (.leaf 5079)) (.node (.node (.leaf 21689) (.leaf 20409)) (.leaf 18361)))))) (.node (.node (.node (.leaf 27481) (.node (.node (.leaf 61764) (.node (.node (.leaf 47319) (.leaf 18007)) (.node (.node (.leaf 64810) (.leaf 64215)) (.leaf 7489)))) (.node (.leaf 61384) (.leaf 62401)))) (.node (.node (.node (.node (.leaf 60234) (.node (.node (.leaf 63285) (.node (.leaf 62901) (.leaf 63541))) (.leaf 7361))) (.leaf 64181)) (.node (.leaf 63319) (.leaf 7745))) (.node (.leaf 23257) (.node (.leaf 61252) (.node (.leaf 10199) (.node (.node (.leaf 63801) (.leaf 62935)) (.leaf 7617))))))) (.node (.node (.leaf 21683) (.node (.leaf 3891) (.node (.leaf 1075) (.leaf 4787)))) (.node (.leaf 8883) (.leaf 9907)))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 57047) (.leaf 33241)) (.node (.leaf 60586) (.node (.node (.leaf 39763) (.leaf 49107)) (.leaf 58323)))) (.node (.leaf 17367) (.node (.leaf 60458) (.leaf 60330)))) (.node (.node (.node (.leaf 64714) (.node (.node (.leaf 39379) (.node (.leaf 20435) (.leaf 48339))) (.leaf 57811))) (.node (.leaf 50387) (.leaf 59219))) (.node (.leaf 30809) (.node (.leaf 64964) (.node (.node (.leaf 39891) (.leaf 49619)) (.leaf 58707)))))) (.node (.node (.node (.leaf 38873) (.node (.leaf 45623) (.node (.leaf 24147) (.leaf 40915)))) (.leaf 49847)) (.node (.node (.leaf 63795) (.node (.leaf 23251) (.leaf 51539))) (.node (.leaf 61256) (.leaf 62145))))) (.node (.node (.leaf 39897) (.node (.leaf 30803) (.leaf 53075))) (.node (.leaf 64968) (.leaf 7873)))) (.node (.node (.node (.node (.node (.leaf 44609) (.node (.leaf 49205) (.node (.node (.leaf 48565) (.leaf 50485)) (.leaf 49845)))) (.node (.node (.leaf 40921) (.leaf 24153)) (.node (.leaf 38867) (.leaf 43317)))) (.node (.leaf 45621) (.leaf 8129))) (.node (.leaf 47285) (.leaf 47797))) (.node (.node (.node (.node (.leaf 44737) (.node (.leaf 58421) (.node (.node (.leaf 58037) (.leaf 59317)) (.leaf 58933)))) (.node (.leaf 51765) (.leaf 52661))) (.node (.node (.leaf 53301) (.leaf 54581)) (.node (.leaf 55221) (.leaf 56117)))) (.node (.leaf 57013) (.leaf 57525)))))) (.node (.node (.node (.leaf 64802) (.node (.leaf 27475) (.leaf 52563))) (.node (.node (.leaf 61380) (.leaf 1239)) (.node (.node (.leaf 61768) (.leaf 64674)) (.leaf 62273)))) (.node (.node (.node (.leaf 39769) (.node (.leaf 33235) (.leaf 54355))) (.node (.leaf 60450) (.node (.leaf 9175) (.node (.node (.leaf 60578) (.leaf 60194)) (.leaf 8001))))) (.node (.node (.node (.leaf 59351) (.leaf 36313)) (.node (.leaf 62637) (.node (.leaf 34387) (.leaf 55123)))) (.node (.node (.leaf 61508) (.node (.node (.leaf 50519) (.leaf 21847)) (.node (.leaf 62509) (.leaf 6849)))) (.node (.leaf 61640) (.leaf 61889))))))

theorem wits_ok :
    (candsFromSlice slice1 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice1.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice1 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk1
