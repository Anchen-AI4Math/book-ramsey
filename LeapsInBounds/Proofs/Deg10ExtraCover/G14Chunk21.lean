module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk21

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 32090) (.leaf 48049)) (.node (.leaf 43057) (.leaf 48817))) (.node (.node (.leaf 50609) (.leaf 41905)) (.node (.node (.leaf 14936) (.leaf 12114)) (.leaf 50225)))) (.node (.node (.node (.leaf 25818) (.leaf 52373)) (.node (.leaf 54165) (.node (.leaf 54933) (.leaf 51249)))) (.node (.node (.leaf 56644) (.leaf 22082)) (.leaf 50754)))) (.node (.node (.node (.node (.leaf 14124) (.node (.node (.leaf 5338) (.leaf 13996)) (.leaf 13868))) (.node (.leaf 13740) (.node (.leaf 13612) (.leaf 13484)))) (.node (.node (.leaf 10458) (.node (.node (.leaf 55512) (.node (.leaf 58245) (.node (.leaf 35288) (.leaf 34258)))) (.leaf 56388))) (.node (.node (.leaf 3766) (.leaf 9782)) (.node (.leaf 20022) (.leaf 20918))))) (.node (.node (.node (.node (.leaf 49494) (.leaf 56469)) (.node (.node (.leaf 57733) (.leaf 25159)) (.leaf 57861))) (.node (.node (.leaf 52245) (.node (.node (.leaf 51414) (.leaf 54037)) (.node (.leaf 54805) (.leaf 55701)))) (.node (.node (.node (.leaf 59141) (.leaf 25031)) (.leaf 36818)) (.leaf 16978)))) (.node (.leaf 52950) (.node (.leaf 58629) (.node (.leaf 56516) (.leaf 58757))))))) (.node (.node (.node (.leaf 51077) (.node (.leaf 50821) (.leaf 9306))) (.node (.node (.leaf 50949) (.node (.leaf 51461) (.node (.node (.leaf 33496) (.leaf 36050)) (.leaf 36945)))) (.node (.leaf 51333) (.leaf 51589)))) (.leaf 52485))) (.node (.node (.node (.node (.leaf 40758) (.node (.leaf 24410) (.leaf 45366))) (.node (.leaf 40258) (.node (.node (.leaf 43190) (.leaf 21954)) (.leaf 50102)))) (.node (.node (.node (.node (.leaf 53509) (.leaf 14284)) (.leaf 31066)) (.node (.leaf 52997) (.node (.leaf 52869) (.leaf 53125)))) (.node (.leaf 54277) (.node (.leaf 50900) (.leaf 54405))))) (.node (.leaf 55045) (.node (.leaf 55941) (.leaf 55813))))) (.node (.node (.node (.node (.leaf 51989) (.node (.leaf 51000) (.leaf 55445))) (.node (.node (.node (.leaf 42424) (.leaf 14540)) (.leaf 39130)) (.leaf 46888))) (.node (.node (.node (.node (.node (.leaf 25511) (.leaf 25383)) (.node (.leaf 25255) (.leaf 24743))) (.node (.node (.leaf 20186) (.leaf 24615)) (.leaf 24487))) (.node (.leaf 24871) (.leaf 25895))) (.node (.node (.node (.node (.node (.node (.leaf 29752) (.leaf 14412)) (.leaf 19158)) (.node (.leaf 28472) (.leaf 26168))) (.node (.node (.leaf 31160) (.leaf 24888)) (.node (.leaf 22328) (.leaf 36392)))) (.node (.leaf 40354) (.leaf 33074))) (.node (.node (.node (.node (.leaf 25521) (.leaf 31793)) (.node (.leaf 38449) (.leaf 38577))) (.node (.node (.leaf 30641) (.node (.leaf 19418) (.leaf 36145))) (.node (.leaf 39601) (.leaf 23089)))) (.node (.leaf 40369) (.leaf 6610)))))) (.node (.node (.node (.node (.leaf 13368) (.leaf 4280)) (.node (.node (.node (.node (.leaf 56709) (.node (.leaf 57221) (.leaf 47962))) (.leaf 38106)) (.node (.leaf 55894) (.node (.leaf 18650) (.leaf 53653)))) (.node (.leaf 56837) (.leaf 22866)))) (.node (.node (.node (.leaf 47450) (.leaf 37722)) (.node (.leaf 18138) (.leaf 53909))) (.leaf 27346))) (.node (.leaf 50594) (.node (.node (.node (.leaf 57306) (.node (.leaf 37210) (.leaf 52117))) (.node (.node (.node (.leaf 48982) (.leaf 56341)) (.node (.leaf 17626) (.leaf 53781))) (.node (.leaf 54677) (.leaf 55573)))) (.leaf 57349)))))

theorem wits_ok :
    (candsFromSlice slice21 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice21.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice21 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk21
