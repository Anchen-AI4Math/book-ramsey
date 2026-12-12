module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk30

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 26058) (.node (.leaf 44961) (.leaf 44833))) (.leaf 45089)) (.node (.leaf 41137) (.node (.node (.leaf 15448) (.leaf 11474)) (.leaf 45217)))) (.node (.node (.node (.node (.leaf 61756) (.leaf 34505)) (.node (.leaf 60604) (.node (.leaf 35672) (.leaf 33618)))) (.node (.node (.leaf 294) (.node (.leaf 806) (.leaf 934))) (.node (.leaf 550) (.leaf 678)))) (.node (.node (.leaf 64278) (.leaf 64662)) (.node (.leaf 64918) (.leaf 65046))))) (.node (.node (.node (.node (.node (.leaf 64390) (.node (.leaf 63704) (.leaf 60881))) (.node (.leaf 37570) (.node (.leaf 17858) (.leaf 47170)))) (.node (.node (.node (.leaf 52426) (.leaf 27338)) (.leaf 53943)) (.node (.leaf 37698) (.node (.node (.leaf 57639) (.leaf 18114)) (.leaf 47426))))) (.node (.node (.node (.node (.leaf 45353) (.leaf 198)) (.node (.leaf 45225) (.leaf 44841))) (.node (.leaf 45609) (.node (.leaf 45481) (.node (.node (.node (.leaf 11480) (.leaf 15442)) (.leaf 45097)) (.leaf 44969))))) (.node (.leaf 34601) (.leaf 35113)))) (.node (.node (.leaf 19655) (.node (.node (.node (.leaf 62261) (.node (.node (.leaf 63781) (.node (.node (.leaf 33624) (.leaf 35666)) (.leaf 34497))) (.leaf 63909))) (.leaf 64820)) (.node (.node (.node (.leaf 52298) (.node (.leaf 59705) (.leaf 22233))) (.leaf 9431)) (.node (.node (.leaf 63273) (.node (.leaf 37442) (.leaf 34625))) (.node (.leaf 63145) (.leaf 47042)))))) (.node (.node (.node (.leaf 14131) (.node (.leaf 3635) (.node (.leaf 8499) (.leaf 9395)))) (.node (.node (.leaf 7731) (.leaf 6195)) (.node (.node (.leaf 12851) (.leaf 10803)) (.leaf 11699)))) (.node (.leaf 43955) (.leaf 46003)))))) (.node (.node (.node (.node (.leaf 48039) (.node (.leaf 34889) (.node (.node (.leaf 27210) (.leaf 44983)) (.node (.leaf 23891) (.leaf 40659))))) (.node (.leaf 37826) (.node (.node (.leaf 48167) (.leaf 18242)) (.leaf 47554)))) (.leaf 19751)) (.node (.node (.leaf 62392) (.leaf 62648)) (.node (.leaf 61361) (.leaf 62513))))) (.node (.node (.node (.node (.node (.leaf 42680) (.node (.node (.leaf 45752) (.leaf 43704)) (.node (.leaf 26954) (.node (.node (.leaf 38723) (.node (.leaf 19907) (.leaf 47528))) (.leaf 47400))))) (.node (.leaf 11735) (.leaf 47016))) (.node (.node (.node (.node (.leaf 38567) (.node (.leaf 28983) (.node (.node (.leaf 27082) (.leaf 34743)) (.node (.leaf 28115) (.leaf 23863))))) (.leaf 32823)) (.leaf 38695)) (.node (.node (.node (.node (.node (.leaf 30264) (.leaf 454)) (.node (.node (.leaf 26826) (.node (.leaf 26424) (.leaf 32440))) (.node (.leaf 37800) (.leaf 37672)))) (.node (.leaf 6231) (.node (.leaf 22584) (.leaf 37416)))) (.leaf 32434)) (.node (.node (.node (.leaf 24753) (.node (.node (.leaf 26698) (.leaf 34721)) (.node (.leaf 29011) (.leaf 34849)))) (.node (.leaf 34977) (.leaf 22193))) (.leaf 5970))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 12600) (.leaf 7480)) (.leaf 5944)) (.node (.leaf 18216) (.leaf 18088))) (.leaf 10839)) (.leaf 17954)) (.node (.node (.node (.leaf 52170) (.node (.node (.node (.leaf 64034) (.leaf 64162)) (.leaf 35017)) (.node (.leaf 26570) (.node (.leaf 32851) (.leaf 53971))))) (.leaf 8535)) (.node (.leaf 60082) (.leaf 22610)))) (.node (.node (.node (.leaf 64790) (.leaf 34761)) (.node (.leaf 26442) (.node (.leaf 34771) (.leaf 45011)))) (.leaf 26450))) (.node (.leaf 47266) (.leaf 19911)))) (.node (.node (.node (.node (.node (.leaf 52554) (.node (.leaf 62300) (.leaf 1222))) (.leaf 64651)) (.node (.leaf 27466) (.node (.node (.leaf 61781) (.leaf 64779)) (.leaf 61401)))) (.node (.leaf 64200) (.leaf 59729))) (.node (.leaf 47304) (.node (.node (.node (.leaf 17992) (.leaf 7506)) (.leaf 62418)) (.leaf 43730)))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 51146) (.leaf 22858)) (.leaf 53687)) (.node (.leaf 38082) (.node (.node (.leaf 57127) (.leaf 18626)) (.leaf 47938)))) (.node (.leaf 32553) (.leaf 33321))) (.node (.node (.leaf 17095) (.leaf 61722)) (.node (.leaf 44211) (.leaf 46259)))) (.node (.leaf 17447) (.node (.node (.leaf 62008) (.leaf 61594)) (.node (.leaf 61489) (.leaf 61466))))) (.node (.node (.node (.node (.node (.leaf 36903) (.node (.leaf 28727) (.node (.node (.leaf 22730) (.leaf 34487)) (.node (.leaf 27831) (.leaf 23735))))) (.leaf 32311)) (.leaf 37287)) (.leaf 32562)) (.node (.node (.leaf 18466) (.node (.node (.node (.leaf 62618) (.leaf 32841)) (.node (.leaf 22602) (.node (.leaf 35027) (.leaf 45139)))) (.leaf 26578))) (.node (.leaf 47778) (.leaf 17735)))))

theorem wits_ok :
    (candsFromSlice slice30 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice30.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice30 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk30
