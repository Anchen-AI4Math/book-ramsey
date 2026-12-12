module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk20

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20253) (.node (.leaf 19869) (.leaf 19485))) (.node (.leaf 18205) (.leaf 17693))) (.node (.leaf 14749) (.leaf 10525))) (.node (.leaf 2973) (.node (.leaf 5405) (.leaf 3138)))) (.node (.node (.node (.node (.node (.leaf 20125) (.leaf 19357)) (.leaf 18077)) (.node (.leaf 16669) (.leaf 16413))) (.node (.leaf 10397) (.leaf 9245))) (.leaf 3778))) (.node (.node (.node (.node (.node (.leaf 10924) (.node (.leaf 10796) (.leaf 10668))) (.node (.leaf 4156) (.leaf 9501))) (.leaf 3522)) (.node (.node (.node (.node (.node (.leaf 21645) (.leaf 21517)) (.leaf 18845)) (.leaf 13085)) (.leaf 7965)) (.node (.leaf 16566) (.node (.leaf 16541) (.leaf 16285))))) (.node (.leaf 11037) (.node (.node (.node (.node (.leaf 20493) (.leaf 20365)) (.leaf 18717)) (.node (.leaf 14237) (.leaf 12957))) (.node (.leaf 7837) (.leaf 2333)))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 21789) (.node (.leaf 21149) (.leaf 20637))) (.node (.node (.leaf 18461) (.leaf 17949)) (.leaf 17309))) (.node (.leaf 10141) (.leaf 9117))) (.node (.node (.leaf 5021) (.leaf 3906)) (.leaf 1181))) (.node (.node (.node (.leaf 21021) (.leaf 17821)) (.node (.leaf 10013) (.leaf 8989))) (.leaf 4034))) (.node (.node (.node (.node (.leaf 22045) (.leaf 20893)) (.node (.leaf 19997) (.leaf 19101))) (.leaf 9757)) (.node (.leaf 2717) (.leaf 3741)))) (.node (.node (.node (.node (.node (.node (.leaf 21917) (.leaf 11084)) (.leaf 16342)) (.leaf 18973)) (.node (.node (.node (.leaf 16029) (.leaf 14493)) (.leaf 13213)) (.node (.leaf 9629) (.leaf 8733)))) (.node (.leaf 8093) (.node (.leaf 2589) (.node (.node (.leaf 4637) (.leaf 3394)) (.leaf 925))))) (.node (.node (.leaf 14365) (.leaf 8605)) (.leaf 2461)))) (.node (.node (.node (.leaf 10909) (.node (.node (.leaf 19597) (.node (.node (.leaf 14109) (.node (.leaf 12829) (.node (.leaf 11677) (.leaf 10781)))) (.node (.leaf 9373) (.leaf 8477)))) (.node (.node (.leaf 7709) (.leaf 6173)) (.leaf 3650)))) (.node (.node (.node (.node (.node (.leaf 18573) (.leaf 18317)) (.node (.leaf 13981) (.leaf 12701))) (.node (.leaf 7581) (.leaf 2077))) (.node (.leaf 12573) (.leaf 7453))) (.node (.node (.node (.node (.leaf 17549) (.node (.leaf 16909) (.leaf 16781))) (.node (.leaf 17165) (.leaf 17037))) (.node (.leaf 13853) (.node (.leaf 12445) (.leaf 9559)))) (.node (.leaf 7325) (.leaf 1949))))) (.node (.node (.leaf 13725) (.node (.node (.node (.node (.leaf 13619) (.leaf 15155)) (.node (.node (.node (.leaf 15133) (.leaf 13597)) (.node (.leaf 1843) (.leaf 3507))) (.node (.leaf 8243) (.leaf 8221)))) (.node (.leaf 7219) (.node (.leaf 1821) (.leaf 3485)))) (.node (.node (.leaf 13469) (.leaf 12317)) (.node (.leaf 7069) (.leaf 1693))))) (.leaf 13341))))) (.node (.node (.node (.node (.leaf 15757) (.node (.leaf 15885) (.node (.node (.node (.leaf 15629) (.leaf 15501)) (.leaf 15373)) (.node (.node (.leaf 15245) (.leaf 14989)) (.leaf 14861))))) (.leaf 3357)) (.node (.node (.node (.node (.leaf 12045) (.leaf 11917)) (.node (.leaf 12173) (.node (.node (.node (.leaf 11789) (.leaf 11533)) (.leaf 11405)) (.node (.leaf 11277) (.leaf 11149))))) (.node (.leaf 1565) (.leaf 3101))) (.node (.leaf 10637) (.leaf 1437)))) (.node (.node (.leaf 9869) (.leaf 6941)) (.node (.node (.leaf 8845) (.leaf 8333)) (.leaf 6813))))) (.node (.node (.node (.node (.leaf 6541) (.leaf 6413)) (.node (.leaf 6669) (.node (.node (.node (.leaf 6285) (.leaf 6029)) (.leaf 5901)) (.node (.leaf 5773) (.leaf 5645))))) (.leaf 5517)) (.node (.node (.node (.node (.leaf 5261) (.node (.node (.node (.leaf 4877) (.leaf 4749)) (.leaf 4493)) (.node (.leaf 4365) (.leaf 4237)))) (.node (.leaf 2232) (.leaf 4109))) (.node (.leaf 3853) (.leaf 3213))) (.node (.node (.leaf 653) (.node (.node (.leaf 1037) (.leaf 781)) (.node (.node (.leaf 525) (.leaf 397)) (.node (.leaf 269) (.leaf 141))))) (.leaf 13))))

theorem wits_ok :
    (candsFromSlice slice20 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice20.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice20 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk20
