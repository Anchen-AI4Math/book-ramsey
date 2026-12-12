module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk15

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 47281) (.leaf 47793)) (.node (.node (.leaf 43313) (.leaf 8132)) (.node (.node (.leaf 44612) (.leaf 40924)) (.node (.leaf 49201) (.node (.leaf 48561) (.leaf 49841)))))) (.leaf 50481)) (.node (.leaf 56113) (.node (.node (.leaf 44740) (.node (.node (.leaf 58417) (.leaf 58929)) (.leaf 51761))) (.leaf 53297)))) (.node (.node (.node (.leaf 56122) (.node (.node (.node (.leaf 5082) (.leaf 18364)) (.node (.leaf 4796) (.node (.leaf 9916) (.leaf 3900)))) (.leaf 17212))) (.node (.node (.node (.node (.leaf 10202) (.node (.leaf 62938) (.leaf 7620))) (.node (.leaf 51548) (.node (.leaf 59843) (.leaf 62151)))) (.leaf 43844)) (.node (.node (.node (.node (.leaf 3894) (.leaf 4790)) (.leaf 9910)) (.node (.leaf 18358) (.leaf 5073))) (.leaf 20406)))) (.node (.node (.node (.node (.leaf 49622) (.leaf 58710)) (.node (.leaf 53084) (.node (.leaf 44103) (.leaf 7879)))) (.node (.node (.leaf 43322) (.leaf 8135)) (.node (.node (.node (.leaf 51542) (.leaf 62148)) (.node (.node (.leaf 43847) (.leaf 7623)) (.leaf 10193))) (.node (.leaf 59848) (.leaf 62929))))) (.node (.node (.node (.leaf 53078) (.leaf 7876)) (.leaf 58716)) (.node (.leaf 44100) (.leaf 49628)))))) (.node (.node (.node (.node (.leaf 52566) (.node (.leaf 1242) (.leaf 62276))) (.node (.node (.leaf 43719) (.leaf 7495)) (.node (.leaf 62407) (.leaf 18001)))) (.node (.leaf 59720) (.leaf 64209))) (.node (.node (.leaf 57041) (.node (.node (.node (.leaf 54358) (.node (.leaf 9178) (.node (.leaf 60197) (.leaf 8004)))) (.node (.leaf 58332) (.node (.node (.leaf 59971) (.leaf 60325)) (.leaf 17361)))) (.node (.leaf 44484) (.leaf 49116)))) (.node (.node (.leaf 57553) (.node (.leaf 59354) (.leaf 50522))) (.node (.node (.leaf 55126) (.node (.node (.leaf 21850) (.leaf 6852)) (.leaf 61892))) (.node (.node (.leaf 56028) (.leaf 6983)) (.node (.leaf 62023) (.leaf 18513)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24124) (.node (.leaf 23228) (.node (.node (.leaf 30780) (.leaf 38844)) (.leaf 39868)))) (.node (.leaf 39740) (.leaf 36284))) (.node (.node (.leaf 39356) (.leaf 37948)) (.leaf 37052))) (.node (.node (.leaf 34364) (.leaf 27452)) (.leaf 33212))) (.node (.node (.node (.node (.node (.leaf 38838) (.node (.node (.leaf 39862) (.node (.leaf 24118) (.leaf 23222))) (.leaf 30774))) (.node (.leaf 27446) (.node (.leaf 33206) (.leaf 34358)))) (.node (.node (.leaf 37046) (.leaf 37942)) (.leaf 39350))) (.node (.leaf 36278) (.leaf 39734))) (.node (.leaf 40886) (.node (.leaf 47670) (.leaf 48310))))) (.node (.node (.node (.node (.node (.node (.leaf 45649) (.node (.node (.leaf 52698) (.node (.leaf 63836) (.leaf 1110))) (.leaf 64939))) (.node (.leaf 60613) (.leaf 62537))) (.node (.node (.leaf 43975) (.leaf 7751)) (.node (.leaf 60104) (.leaf 63313)))) (.node (.leaf 62658) (.leaf 64845))) (.node (.node (.leaf 51802) (.node (.leaf 7367) (.node (.leaf 59592) (.leaf 63569)))) (.leaf 64186))) (.node (.node (.node (.node (.node (.leaf 53338) (.leaf 20444)) (.leaf 64709)) (.node (.leaf 57820) (.node (.leaf 44356) (.leaf 48348)))) (.node (.leaf 57436) (.leaf 47708))) (.node (.leaf 58970) (.leaf 49882))))) (.node (.node (.node (.node (.leaf 44711) (.leaf 44583)) (.node (.node (.leaf 21210) (.leaf 7108)) (.node (.leaf 43588) (.leaf 44327)))) (.node (.leaf 7236) (.leaf 7079))) (.node (.node (.node (.node (.node (.node (.leaf 58458) (.leaf 17238)) (.leaf 49242)) (.node (.leaf 56918) (.node (.leaf 59427) (.leaf 59555)))) (.leaf 59683)) (.leaf 57430)) (.leaf 21169)))) (.node (.node (.node (.leaf 56924) (.node (.node (.leaf 58065) (.node (.leaf 58074) (.leaf 48602))) (.node (.leaf 20698) (.leaf 20689)))) (.leaf 7364)) (.leaf 57814)))) (.node (.node (.node (.node (.leaf 59345) (.node (.leaf 57562) (.leaf 47834))) (.node (.node (.leaf 56022) (.node (.node (.leaf 18522) (.leaf 6980)) (.leaf 62020))) (.node (.node (.leaf 55132) (.leaf 6855)) (.node (.leaf 61895) (.leaf 21841))))) (.node (.leaf 47322) (.node (.node (.node (.node (.leaf 18010) (.leaf 7492)) (.leaf 62404)) (.node (.leaf 52572) (.node (.leaf 62279) (.leaf 1233)))) (.node (.leaf 43716) (.leaf 64685))))) (.node (.leaf 57050) (.node (.node (.node (.node (.leaf 49110) (.leaf 58326)) (.node (.leaf 17370) (.leaf 60333))) (.node (.node (.leaf 54364) (.node (.leaf 44487) (.leaf 8007))) (.leaf 9169))) (.node (.leaf 59976) (.leaf 60205)))))

theorem wits_ok :
    (candsFromSlice slice15 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice15.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice15 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk15
