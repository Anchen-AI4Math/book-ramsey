module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk0

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 42641) (.leaf 46977)) (.leaf 11714)) (.node (.node (.leaf 980) (.leaf 40593)) (.node (.node (.leaf 42769) (.leaf 8788)) (.leaf 41361)))) (.node (.node (.leaf 31434) (.leaf 41489)) (.leaf 41617))) (.node (.node (.node (.leaf 3384) (.leaf 15784)) (.node (.leaf 4692) (.leaf 11170))) (.node (.leaf 31306) (.node (.leaf 42897) (.leaf 9684))))) (.node (.node (.node (.leaf 23124) (.leaf 42947)) (.leaf 51284)) (.node (.leaf 36948) (.leaf 51073)))) (.node (.node (.node (.node (.leaf 9372) (.leaf 3649)) (.node (.node (.leaf 8242) (.leaf 3484)) (.leaf 4380))) (.node (.node (.node (.node (.node (.node (.leaf 36905) (.leaf 37289)) (.leaf 37161)) (.node (.node (.node (.leaf 9546) (.leaf 17449)) (.leaf 17705)) (.node (.leaf 17321) (.leaf 17577)))) (.node (.node (.node (.leaf 61596) (.leaf 32345)) (.node (.leaf 60444) (.leaf 33730))) (.node (.node (.leaf 26580) (.leaf 52180)) (.node (.node (.node (.leaf 61468) (.leaf 32596)) (.node (.leaf 60316) (.leaf 53844))) (.node (.node (.leaf 60471) (.leaf 33748)) (.node (.leaf 59959) (.leaf 54740))))))) (.node (.node (.leaf 51276) (.leaf 55720)) (.node (.node (.node (.leaf 27704) (.node (.leaf 36008) (.leaf 23608))) (.node (.leaf 28884) (.node (.leaf 33442) (.leaf 33826)))) (.node (.node (.leaf 61340) (.leaf 34644)) (.node (.node (.leaf 9418) (.leaf 60828)) (.leaf 44884)))))) (.node (.node (.leaf 4502) (.leaf 4630)) (.node (.leaf 3370) (.leaf 9606))))) (.node (.node (.node (.leaf 58151) (.node (.leaf 48679) (.leaf 20775))) (.node (.node (.node (.node (.node (.node (.node (.leaf 54711) (.leaf 52151)) (.leaf 53815)) (.node (.leaf 37186) (.leaf 17602))) (.node (.leaf 33449) (.leaf 33705))) (.node (.node (.node (.leaf 60822) (.leaf 9409)) (.leaf 61334)) (.node (.leaf 36003) (.leaf 51270)))) (.node (.node (.node (.node (.leaf 59956) (.leaf 55747)) (.leaf 60468)) (.node (.node (.leaf 33865) (.node (.leaf 44855) (.leaf 23635))) (.node (.leaf 37314) (.leaf 17730)))) (.node (.node (.leaf 60310) (.leaf 61462)) (.node (.leaf 60438) (.leaf 61590))))) (.node (.node (.node (.node (.leaf 28855) (.node (.leaf 34615) (.leaf 27731))) (.node (.node (.leaf 33719) (.leaf 26551)) (.leaf 32567))) (.node (.leaf 36898) (.leaf 32306))) (.node (.leaf 17314) (.node (.leaf 17442) (.leaf 9537)))))) (.node (.node (.leaf 20804) (.leaf 48708)) (.leaf 58180))))

theorem wits_ok :
    (candsFromSlice slice0 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice0.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice0 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk0
