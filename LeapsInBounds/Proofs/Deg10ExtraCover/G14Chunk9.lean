module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk9

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.leaf 23063) (.node (.node (.node (.node (.leaf 28551) (.leaf 29191)) (.leaf 28295)) (.leaf 28423)) (.node (.node (.leaf 22935) (.node (.node (.leaf 340) (.leaf 22167)) (.leaf 34823))) (.node (.node (.leaf 5844) (.leaf 27555)) (.leaf 11348))))) (.node (.node (.leaf 15674) (.node (.node (.node (.leaf 22484) (.leaf 23447)) (.leaf 33799)) (.leaf 33415))) (.node (.node (.node (.leaf 26324) (.leaf 26887)) (.leaf 26119)) (.node (.leaf 22407) (.leaf 22279))))) (.leaf 39191)) (.node (.node (.node (.node (.node (.node (.node (.leaf 19644) (.node (.leaf 4540) (.leaf 17084))) (.node (.leaf 18982) (.leaf 18726))) (.node (.node (.node (.node (.leaf 29320) (.leaf 6727)) (.node (.node (.leaf 24728) (.leaf 5959)) (.node (.leaf 22168) (.leaf 34952)))) (.node (.node (.leaf 27272) (.leaf 27144)) (.node (.leaf 29592) (.node (.leaf 24472) (.node (.leaf 33032) (.leaf 5575)))))) (.node (.leaf 25880) (.node (.leaf 25752) (.leaf 24344))))) (.node (.node (.node (.node (.node (.node (.leaf 24026) (.leaf 27544)) (.leaf 26008)) (.node (.leaf 32136) (.leaf 32008))) (.leaf 31368)) (.node (.leaf 5799) (.leaf 5671))) (.node (.node (.node (.leaf 22792) (.node (.leaf 29464) (.node (.leaf 28312) (.leaf 30984)))) (.leaf 27844)) (.leaf 25112)))) (.leaf 28740)) (.node (.node (.node (.node (.node (.leaf 19622) (.node (.leaf 3638) (.leaf 9398))) (.leaf 967)) (.node (.node (.leaf 839) (.node (.leaf 64436) (.leaf 45004))) (.node (.node (.leaf 27299) (.leaf 26019)) (.node (.leaf 52387) (.leaf 45380))))) (.node (.node (.node (.node (.node (.leaf 40630) (.node (.node (.node (.leaf 23898) (.leaf 34884)) (.leaf 44982)) (.node (.leaf 27203) (.leaf 48038)))) (.leaf 962)) (.node (.leaf 14138) (.node (.node (.node (.leaf 59700) (.node (.leaf 22228) (.leaf 52291))) (.leaf 44876)) (.leaf 60852)))) (.node (.node (.leaf 295) (.leaf 167)) (.leaf 1319))) (.node (.node (.leaf 62264) (.node (.node (.leaf 64663) (.leaf 64279)) (.leaf 64274))) (.node (.leaf 61745) (.leaf 34500))))) (.node (.leaf 1186) (.node (.leaf 1314) (.leaf 162))))) (.node (.node (.node (.node (.leaf 852) (.leaf 23825)) (.node (.node (.node (.leaf 29347) (.leaf 6740)) (.leaf 23953)) (.node (.leaf 30481) (.leaf 12244)))) (.node (.node (.leaf 15546) (.node (.node (.node (.leaf 22996) (.leaf 35841)) (.leaf 23569)) (.leaf 35969))) (.node (.node (.node (.leaf 22657) (.leaf 17108)) (.leaf 22785)) (.leaf 29457)))) (.node (.leaf 4564) (.leaf 5666))))

theorem wits_ok :
    (candsFromSlice slice9 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice9.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice9 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk9
