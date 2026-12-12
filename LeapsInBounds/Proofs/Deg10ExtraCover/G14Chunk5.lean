module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk5

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 27157) (.leaf 34069)) (.node (.leaf 40069) (.node (.node (.leaf 15320) (.leaf 11858)) (.leaf 36629)))) (.node (.node (.node (.leaf 27285) (.leaf 29333)) (.node (.leaf 33045) (.node (.leaf 34197) (.leaf 35989)))) (.node (.leaf 20034) (.leaf 40197)))) (.node (.node (.node (.node (.leaf 27849) (.leaf 34965)) (.node (.leaf 36373) (.node (.leaf 39685) (.node (.node (.leaf 35544) (.leaf 34002)) (.leaf 37397))))) (.node (.node (.node (.leaf 5798) (.leaf 6694)) (.node (.leaf 5542) (.node (.leaf 5926) (.leaf 4561)))) (.node (.leaf 6310) (.leaf 6438)))) (.node (.node (.node (.node (.leaf 25109) (.node (.leaf 31381) (.leaf 18759))) (.node (.node (.leaf 39301) (.leaf 38165)) (.leaf 39429))) (.leaf 19015)) (.node (.leaf 39813) (.leaf 39941))))) (.node (.node (.node (.node (.node (.leaf 25733) (.leaf 25861)) (.node (.node (.leaf 24453) (.leaf 24709)) (.leaf 24581))) (.node (.leaf 25221) (.node (.node (.leaf 25605) (.leaf 20162)) (.leaf 25349)))) (.node (.node (.node (.node (.leaf 24325) (.leaf 5702)) (.node (.leaf 23429) (.leaf 23557))) (.node (.leaf 24069) (.node (.leaf 24197) (.node (.node (.node (.leaf 11352) (.leaf 15698)) (.leaf 23685)) (.leaf 23813))))) (.node (.leaf 27653) (.leaf 28165)))) (.node (.node (.node (.leaf 22789) (.node (.leaf 22149) (.leaf 17105))) (.node (.node (.leaf 22277) (.node (.leaf 23173) (.node (.node (.node (.leaf 22405) (.leaf 22917)) (.leaf 22533)) (.leaf 22661)))) (.leaf 23301))) (.node (.leaf 19665) (.leaf 27397))))) (.node (.node (.node (.node (.node (.leaf 30981) (.node (.leaf 28309) (.leaf 29461))) (.node (.leaf 30725) (.leaf 30853))) (.node (.leaf 29589) (.node (.leaf 33157) (.leaf 33285)))) (.node (.node (.node (.node (.node (.leaf 32005) (.leaf 32133)) (.node (.leaf 27541) (.node (.leaf 26005) (.leaf 24019)))) (.node (.leaf 31493) (.node (.node (.leaf 31877) (.leaf 20290)) (.leaf 31621)))) (.leaf 19239)) (.node (.leaf 35077) (.leaf 2481)))) (.node (.leaf 34309) (.leaf 36229)))) (.node (.node (.node (.node (.node (.leaf 24853) (.node (.leaf 26133) (.node (.leaf 28437) (.leaf 29717)))) (.node (.node (.node (.leaf 31125) (.leaf 19143)) (.leaf 14417)) (.node (.leaf 33429) (.leaf 35221)))) (.node (.node (.leaf 36485) (.node (.leaf 28565) (.leaf 29845))) (.node (.node (.leaf 11607) (.leaf 15953)) (.leaf 35349)))) (.node (.node (.node (.node (.node (.leaf 38439) (.leaf 38311)) (.node (.leaf 27925) (.node (.leaf 26645) (.leaf 27959)))) (.node (.node (.leaf 32661) (.leaf 26679)) (.leaf 32695))) (.leaf 38277)) (.node (.node (.node (.node (.node (.node (.leaf 30008) (.leaf 6086)) (.node (.leaf 26261) (.leaf 29973))) (.node (.leaf 6103) (.node (.leaf 22456) (.leaf 35477)))) (.leaf 32946)) (.node (.node (.node (.node (.node (.leaf 37637) (.leaf 6214)) (.leaf 37765)) (.node (.leaf 26389) (.node (.leaf 26835) (.leaf 30229)))) (.node (.node (.leaf 32405) (.leaf 471)) (.node (.leaf 33557) (.leaf 35605)))) (.node (.leaf 37509) (.leaf 594)))) (.node (.node (.node (.node (.leaf 25265) (.leaf 31537)) (.node (.leaf 27029) (.leaf 29139))) (.node (.leaf 32917) (.node (.leaf 33941) (.leaf 22961)))) (.leaf 6354))))) (.node (.node (.node (.node (.node (.node (.leaf 13752) (.node (.leaf 5816) (.leaf 16680))) (.node (.leaf 10711) (.node (.leaf 312) (.leaf 16552)))) (.leaf 10930)) (.node (.node (.node (.node (.leaf 36741) (.node (.leaf 37125) (.leaf 37253))) (.node (.leaf 27797) (.node (.leaf 28693) (.leaf 30101)))) (.node (.leaf 32277) (.node (.leaf 8407) (.node (.leaf 34453) (.leaf 21585))))) (.node (.leaf 36997) (.leaf 22738)))) (.node (.node (.node (.leaf 38661) (.node (.leaf 28053) (.leaf 28949))) (.node (.leaf 32789) (.node (.leaf 34709) (.leaf 849)))) (.leaf 27090))) (.node (.leaf 19527) (.node (.node (.node (.leaf 38021) (.node (.node (.leaf 24981) (.leaf 27721)) (.node (.leaf 26517) (.node (.leaf 28821) (.leaf 30357))))) (.node (.node (.leaf 32533) (.node (.node (.leaf 31253) (.leaf 18887)) (.node (.leaf 34581) (.leaf 8657)))) (.node (.leaf 33685) (.leaf 35733)))) (.leaf 37893)))))

theorem wits_ok :
    (candsFromSlice slice5 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice5.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice5 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk5
