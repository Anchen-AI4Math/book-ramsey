module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk6

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 2220) (.leaf 2092)) (.leaf 1964)) (.node (.leaf 1836) (.leaf 1708))) (.node (.node (.node (.node (.leaf 3290) (.leaf 5174)) (.leaf 10294)) (.leaf 20790)) (.leaf 21302))) (.node (.node (.node (.node (.leaf 50006) (.leaf 59094)) (.leaf 65180)) (.node (.node (.node (.leaf 51926) (.leaf 63030)) (.leaf 63448)) (.leaf 12482))) (.node (.node (.leaf 39508) (.node (.node (.leaf 53462) (.leaf 20564)) (.node (.leaf 48468) (.leaf 41676)))) (.node (.leaf 57940) (.leaf 65345))))) (.node (.node (.node (.node (.leaf 52822) (.node (.leaf 90) (.leaf 63956))) (.leaf 63192)) (.node (.leaf 12866) (.leaf 46018))) (.node (.node (.leaf 46538) (.node (.leaf 55382) (.node (.node (.leaf 13130) (.leaf 9044)) (.leaf 60713)))) (.node (.leaf 61097) (.leaf 46274))))) (.node (.node (.node (.node (.node (.node (.leaf 40538) (.leaf 38996)) (.leaf 48694)) (.node (.node (.leaf 43446) (.leaf 13250)) (.leaf 46658))) (.node (.node (.node (.node (.node (.node (.leaf 1366) (.leaf 64299)) (.leaf 60873)) (.leaf 64088)) (.node (.node (.leaf 47192) (.leaf 37592)) (.node (.node (.leaf 64555) (.node (.node (.node (.leaf 17880) (.leaf 12610)) (.leaf 63682)) (.leaf 64449))) (.leaf 45762)))) (.node (.leaf 62808) (.node (.node (.leaf 60986) (.node (.leaf 12738) (.leaf 63658))) (.leaf 45890)))) (.node (.node (.node (.node (.node (.leaf 2380) (.node (.leaf 65093) (.leaf 40020))) (.node (.leaf 49748) (.leaf 41548))) (.node (.leaf 58836) (.leaf 65473))) (.node (.node (.leaf 23380) (.leaf 41420)) (.node (.leaf 51668) (.leaf 61108)))) (.node (.node (.leaf 46410) (.leaf 30932)) (.node (.node (.node (.leaf 53204) (.leaf 65601)) (.leaf 12994)) (.leaf 46146)))))) (.node (.node (.node (.node (.leaf 17494) (.leaf 46282)) (.leaf 33364)) (.node (.leaf 57174) (.leaf 60707))) (.node (.node (.node (.leaf 54484) (.leaf 60963)) (.node (.leaf 13122) (.leaf 60835))) (.leaf 46530)))) (.node (.node (.node (.node (.leaf 46154) (.leaf 13002)) (.node (.leaf 65436) (.leaf 46402))) (.leaf 65308)) (.node (.leaf 58198) (.leaf 65217))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2892) (.leaf 2902)) (.node (.leaf 65152) (.leaf 65195))) (.node (.leaf 64602) (.leaf 61001))) (.node (.node (.node (.leaf 42198) (.node (.leaf 65280) (.leaf 65408))) (.leaf 61123)) (.node (.node (.leaf 42188) (.node (.leaf 61144) (.node (.leaf 65536) (.leaf 65451)))) (.leaf 65323)))) (.node (.leaf 61010) (.leaf 64577))) (.node (.leaf 54456) (.node (.node (.leaf 41932) (.node (.leaf 51640) (.node (.leaf 53176) (.leaf 58808)))) (.leaf 57912)))) (.node (.node (.leaf 2636) (.node (.leaf 45496) (.leaf 24276))) (.node (.node (.node (.leaf 41044) (.leaf 41804)) (.leaf 49720)) (.leaf 48440)))) (.node (.node (.node (.node (.leaf 2508) (.leaf 19286)) (.node (.node (.leaf 35128) (.leaf 28244)) (.leaf 33336))) (.node (.node (.leaf 31928) (.leaf 25656)) (.node (.node (.node (.leaf 24248) (.leaf 40120)) (.node (.leaf 23352) (.node (.leaf 30904) (.leaf 39992)))) (.leaf 39480)))) (.node (.node (.node (.node (.leaf 19798) (.leaf 46026)) (.leaf 35156)) (.node (.node (.node (.leaf 48214) (.leaf 57686)) (.node (.leaf 12874) (.leaf 63188))) (.node (.node (.leaf 45524) (.leaf 41164)) (.node (.leaf 63960) (.leaf 65063))))) (.node (.leaf 64562) (.leaf 82))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4920) (.node (.leaf 10040) (.leaf 4052))) (.leaf 9016)) (.node (.leaf 21048) (.leaf 20536))) (.node (.leaf 4948) (.leaf 12322))) (.node (.leaf 45898) (.node (.leaf 56278) (.node (.node (.leaf 12746) (.leaf 10068)) (.leaf 62804))))) (.node (.node (.leaf 45770) (.leaf 37588)) (.node (.node (.node (.leaf 12618) (.leaf 17876)) (.leaf 64084)) (.node (.leaf 47188) (.leaf 64289))))) (.node (.node (.leaf 46754) (.leaf 41292)) (.node (.node (.node (.leaf 49366) (.leaf 58582)) (.node (.leaf 12490) (.leaf 63444))) (.leaf 63037))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2764) (.leaf 14678)) (.node (.node (.leaf 59069) (.node (.leaf 46794) (.leaf 58557))) (.leaf 58173))) (.node (.node (.leaf 57661) (.leaf 25684)) (.leaf 57149))) (.node (.node (.leaf 56253) (.leaf 55357)) (.node (.leaf 42060) (.leaf 53437)))) (.node (.leaf 52797) (.leaf 51901))) (.node (.node (.node (.node (.node (.leaf 1612) (.leaf 16214)) (.node (.node (.leaf 49981) (.node (.leaf 46666) (.leaf 49341))) (.leaf 48701))) (.node (.leaf 48189) (.leaf 31956))) (.leaf 13258)) (.node (.node (.leaf 43453) (.leaf 39000)) (.node (.leaf 42173) (.leaf 40530))))) (.node (.node (.node (.node (.node (.leaf 1484) (.leaf 21462)) (.node (.leaf 21309) (.leaf 20797))) (.node (.node (.leaf 19773) (.leaf 19261)) (.leaf 17469))) (.node (.node (.leaf 16189) (.leaf 14653)) (.leaf 10301))) (.node (.leaf 2877) (.node (.node (.leaf 5181) (.leaf 3282)) (.leaf 1341))))))

theorem wits_ok :
    (candsFromSlice slice6 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice6.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice6 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk6
