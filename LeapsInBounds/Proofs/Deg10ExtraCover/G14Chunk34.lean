module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk34

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 27594) (.node (.leaf 26902) (.leaf 29206))) (.node (.leaf 34838) (.leaf 33814))) (.node (.leaf 30486) (.node (.node (.leaf 15576) (.leaf 12242)) (.leaf 35862)))) (.node (.node (.node (.node (.leaf 22406) (.node (.leaf 22150) (.node (.leaf 22918) (.leaf 23046)))) (.leaf 22534)) (.node (.leaf 22662) (.leaf 17106))) (.node (.leaf 28310) (.leaf 29462)))) (.node (.node (.node (.node (.leaf 28566) (.node (.leaf 29846) (.node (.node (.leaf 11608) (.leaf 15954)) (.leaf 35350)))) (.leaf 29974)) (.node (.node (.leaf 11321) (.node (.leaf 5817) (.leaf 313))) (.node (.node (.leaf 16681) (.leaf 16553)) (.leaf 15289)))) (.node (.node (.node (.leaf 27690) (.node (.node (.leaf 26246) (.node (.leaf 26374) (.leaf 26502))) (.node (.node (.leaf 27014) (.leaf 26758)) (.node (.leaf 19666) (.leaf 27142))))) (.node (.node (.node (.node (.leaf 32390) (.node (.leaf 32262) (.leaf 32518))) (.node (.node (.leaf 24470) (.node (.node (.node (.leaf 32646) (.leaf 32902)) (.leaf 32774)) (.leaf 28737))) (.leaf 29590))) (.leaf 34566)) (.node (.node (.node (.leaf 23446) (.leaf 22489)) (.node (.leaf 33542) (.leaf 33670))) (.node (.node (.leaf 33926) (.leaf 28865)) (.leaf 34054))))) (.node (.node (.node (.leaf 15667) (.leaf 563)) (.node (.leaf 6323) (.node (.leaf 10931) (.leaf 11827)))) (.leaf 30614))))) (.node (.node (.leaf 26836) (.leaf 30230)) (.node (.node (.node (.leaf 23702) (.node (.node (.node (.leaf 27798) (.leaf 28694)) (.leaf 34454)) (.node (.leaf 22739) (.leaf 36870)))) (.node (.node (.leaf 30102) (.leaf 21586)) (.leaf 36614))) (.node (.leaf 28822) (.leaf 30358))))) (.node (.node (.node (.node (.node (.node (.leaf 24710) (.leaf 24582)) (.node (.node (.leaf 25222) (.node (.leaf 20163) (.leaf 25350))) (.leaf 25478))) (.node (.leaf 24966) (.leaf 25094))) (.node (.node (.node (.leaf 27542) (.node (.leaf 26006) (.leaf 24020))) (.node (.node (.leaf 31494) (.node (.leaf 20291) (.leaf 31622))) (.leaf 31750))) (.node (.leaf 31238) (.leaf 31366)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 27926) (.node (.leaf 26646) (.leaf 27960))) (.node (.leaf 26680) (.leaf 32696))) (.node (.leaf 38278) (.leaf 38406))) (.leaf 38150)) (.leaf 29140)) (.node (.node (.leaf 23830) (.node (.node (.node (.leaf 28054) (.leaf 28950)) (.leaf 34710)) (.node (.leaf 27091) (.leaf 38534)))) (.leaf 850))) (.node (.node (.node (.leaf 23958) (.node (.node (.node (.leaf 27978) (.leaf 29078)) (.leaf 28961)) (.node (.leaf 29089) (.leaf 29217)))) (.leaf 28321)) (.node (.leaf 29345) (.leaf 6738))))) (.node (.node (.node (.node (.node (.node (.leaf 6072) (.leaf 10680)) (.node (.leaf 19496) (.leaf 19368))) (.node (.node (.leaf 440) (.node (.leaf 8376) (.leaf 18856))) (.leaf 18728))) (.leaf 8626)) (.node (.node (.node (.leaf 23574) (.node (.leaf 35462) (.node (.leaf 27670) (.node (.leaf 32979) (.leaf 36102))))) (.node (.leaf 35590) (.leaf 35718))) (.leaf 22994))) (.node (.node (.leaf 35545) (.node (.node (.leaf 27850) (.leaf 34966)) (.node (.leaf 34003) (.leaf 39558)))) (.leaf 37398))))) (.node (.node (.node (.leaf 36521) (.node (.node (.leaf 23594) (.leaf 44806)) (.leaf 43030))) (.node (.node (.leaf 26964) (.leaf 42646)) (.node (.leaf 33876) (.leaf 42774)))) (.node (.leaf 29268) (.leaf 8754)))

theorem wits_ok :
    (candsFromSlice slice34 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice34.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice34 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk34
