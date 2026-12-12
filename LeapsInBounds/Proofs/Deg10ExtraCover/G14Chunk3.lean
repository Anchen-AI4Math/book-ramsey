module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk3

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 23948) (.node (.leaf 23820) (.leaf 23564))) (.leaf 23692)) (.node (.node (.leaf 15704) (.leaf 11346)) (.leaf 23436))) (.node (.node (.node (.node (.leaf 22668) (.leaf 17113)) (.leaf 22540)) (.node (.leaf 23052) (.node (.node (.leaf 22924) (.leaf 22412)) (.leaf 22156)))) (.node (.leaf 29468) (.leaf 28316)))) (.node (.node (.node (.node (.node (.leaf 30476) (.leaf 29386)) (.node (.node (.leaf 30348) (.leaf 30220)) (.leaf 30092))) (.node (.leaf 29964) (.node (.leaf 16706) (.leaf 29836)))) (.node (.node (.leaf 36636) (.node (.node (.node (.leaf 11864) (.leaf 15314)) (.leaf 34076)) (.leaf 27164))) (.node (.node (.node (.leaf 12217) (.node (.leaf 6713) (.leaf 825))) (.node (.leaf 8633) (.leaf 21561))) (.node (.node (.leaf 16578) (.leaf 19641)) (.leaf 15929))))) (.node (.node (.node (.leaf 37404) (.node (.leaf 39564) (.node (.node (.node (.leaf 34008) (.leaf 35538)) (.leaf 34972)) (.leaf 27841)))) (.node (.node (.node (.leaf 35852) (.leaf 23001)) (.node (.leaf 35724) (.leaf 35596))) (.node (.node (.leaf 35468) (.leaf 27676)) (.leaf 35340)))) (.node (.node (.leaf 15539) (.node (.node (.leaf 18851) (.leaf 435)) (.leaf 8371))) (.node (.leaf 6067) (.node (.leaf 10675) (.leaf 11571))))))) (.node (.node (.leaf 28362) (.node (.node (.leaf 38211) (.node (.leaf 18755) (.leaf 31388))) (.leaf 25116))) (.node (.leaf 31260) (.leaf 24988)))) (.node (.node (.node (.node (.node (.leaf 30620) (.node (.node (.leaf 38556) (.leaf 36124)) (.node (.node (.leaf 38428) (.node (.leaf 19395) (.leaf 31772))) (.leaf 25500)))) (.leaf 36892)) (.node (.leaf 29258) (.node (.node (.leaf 38300) (.node (.leaf 19523) (.leaf 31644))) (.leaf 25372)))) (.node (.node (.node (.node (.leaf 29196) (.node (.leaf 29111) (.node (.node (.leaf 29068) (.leaf 28940)) (.node (.leaf 27987) (.leaf 23991))))) (.node (.node (.leaf 28812) (.leaf 26807)) (.leaf 28684))) (.leaf 28556)) (.node (.node (.node (.node (.node (.leaf 29130) (.node (.leaf 27064) (.leaf 32952))) (.node (.leaf 31516) (.leaf 25244))) (.leaf 22712)) (.node (.node (.node (.leaf 34828) (.node (.node (.leaf 29002) (.leaf 34700)) (.node (.leaf 26707) (.leaf 24732)))) (.node (.leaf 34572) (.leaf 34444))) (.leaf 338))) (.node (.node (.node (.leaf 27553) (.node (.node (.leaf 27937) (.leaf 28065)) (.node (.leaf 27916) (.leaf 27532)))) (.node (.leaf 27681) (.leaf 27788))) (.leaf 5842))))) (.node (.node (.node (.node (.node (.node (.leaf 6328) (.leaf 10936)) (.node (.leaf 20264) (.leaf 20136))) (.leaf 568)) (.node (.node (.node (.leaf 33804) (.node (.leaf 33932) (.node (.leaf 28874) (.node (.leaf 32723) (.leaf 24604))))) (.node (.leaf 33676) (.leaf 33548))) (.leaf 22482))) (.node (.node (.node (.leaf 26892) (.node (.leaf 27020) (.node (.leaf 26764) (.node (.leaf 26636) (.leaf 25996))))) (.node (.leaf 26508) (.leaf 26380))) (.leaf 26322))) (.node (.node (.node (.leaf 29596) (.leaf 32908)) (.node (.node (.leaf 28746) (.leaf 32780)) (.node (.leaf 32652) (.leaf 24476)))) (.node (.node (.leaf 32524) (.leaf 32396)) (.leaf 32268)))))

theorem wits_ok :
    (candsFromSlice slice3 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice3.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice3 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk3
