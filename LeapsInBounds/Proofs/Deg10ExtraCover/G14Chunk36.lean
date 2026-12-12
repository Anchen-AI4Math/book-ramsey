module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk36

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 6986) (.node (.leaf 62026) (.leaf 18516))) (.node (.leaf 62636) (.node (.leaf 61507) (.leaf 61639)))) (.leaf 47828)) (.node (.node (.leaf 56024) (.node (.node (.leaf 36312) (.leaf 34386)) (.leaf 62508))) (.leaf 57556))) (.node (.node (.node (.leaf 59686) (.node (.node (.leaf 59558) (.leaf 60070)) (.node (.leaf 59814) (.leaf 59942)))) (.node (.leaf 37074) (.leaf 17234))) (.node (.node (.leaf 20692) (.leaf 48596)) (.leaf 58068)))) (.node (.node (.node (.node (.node (.node (.leaf 6858) (.node (.leaf 61898) (.leaf 21844))) (.node (.leaf 62501) (.node (.leaf 61635) (.leaf 61511)))) (.leaf 50516)) (.node (.node (.leaf 55128) (.node (.node (.leaf 34392) (.leaf 36306)) (.leaf 62629))) (.leaf 59348))) (.node (.leaf 1236) (.leaf 61383))) (.node (.node (.leaf 44490) (.node (.node (.node (.leaf 8010) (.leaf 9172)) (.leaf 60201)) (.node (.leaf 60585) (.leaf 60457)))) (.node (.leaf 39762) (.leaf 49106))))) (.node (.node (.node (.node (.node (.leaf 62250) (.node (.leaf 62122) (.leaf 60353))) (.node (.leaf 37970) (.node (.node (.leaf 18386) (.leaf 62378)) (.leaf 47698)))) (.node (.node (.node (.leaf 49876) (.leaf 58964)) (.leaf 51796)) (.node (.node (.leaf 44362) (.leaf 64713)) (.node (.leaf 39378) (.node (.node (.leaf 53332) (.leaf 20434)) (.leaf 48338)))))) (.node (.leaf 52692) (.node (.node (.node (.node (.leaf 44234) (.leaf 61731)) (.node (.leaf 61219) (.leaf 60481))) (.node (.node (.leaf 54612) (.node (.leaf 21714) (.leaf 61347))) (.leaf 50386))) (.leaf 55252)))) (.node (.node (.node (.leaf 44106) (.node (.leaf 7882) (.leaf 64963))) (.node (.leaf 39890) (.leaf 49618))) (.node (.leaf 17364) (.leaf 57044))))) (.node (.node (.node (.node (.node (.leaf 52536) (.leaf 54328)) (.node (.leaf 59192) (.node (.node (.node (.leaf 51512) (.node (.leaf 53048) (.leaf 58680))) (.leaf 58296)) (.leaf 57784)))) (.node (.leaf 50360) (.node (.node (.leaf 40888) (.node (.leaf 49592) (.leaf 49080))) (.leaf 48312)))) (.node (.node (.node (.node (.leaf 27448) (.leaf 33208)) (.node (.node (.leaf 24120) (.node (.node (.leaf 23224) (.node (.leaf 30776) (.leaf 39864))) (.leaf 39736))) (.leaf 39352))) (.node (.leaf 38834) (.node (.leaf 30770) (.leaf 33202)))) (.node (.node (.node (.leaf 43978) (.leaf 64841)) (.node (.node (.leaf 7754) (.leaf 63316)) (.node (.leaf 45652) (.node (.node (.leaf 63832) (.leaf 64935)) (.leaf 60609))))) (.leaf 1106)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4792) (.node (.leaf 9912) (.leaf 3896))) (.node (.leaf 1080) (.node (.leaf 8888) (.leaf 21688)))) (.leaf 20408)) (.node (.leaf 5076) (.leaf 8882))) (.node (.node (.leaf 43850) (.node (.node (.node (.leaf 7626) (.leaf 10196)) (.leaf 62932)) (.node (.leaf 63794) (.leaf 61255)))) (.leaf 23250))) (.node (.node (.leaf 43722) (.node (.node (.node (.node (.leaf 7498) (.leaf 18004)) (.leaf 64212)) (.node (.leaf 64801) (.leaf 61767))) (.node (.leaf 47316) (.leaf 64673)))) (.leaf 27474))) (.node (.leaf 64189) (.node (.node (.node (.leaf 7370) (.leaf 63572)) (.leaf 63293)) (.node (.leaf 62909) (.leaf 60225))))))) (.node (.node (.node (.leaf 1364) (.leaf 60871)) (.node (.node (.leaf 51924) (.node (.leaf 52820) (.leaf 55380))) (.node (.leaf 17492) (.leaf 57172)))) (.node (.node (.leaf 38962) (.node (.leaf 30898) (.leaf 33330))) (.node (.leaf 5204) (.leaf 9010))))

theorem wits_ok :
    (candsFromSlice slice36 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice36.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice36 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk36
