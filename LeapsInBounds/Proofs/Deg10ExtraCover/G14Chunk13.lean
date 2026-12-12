module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk13

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 24666) (.leaf 36164)) (.leaf 53921)) (.leaf 30163)) (.node (.leaf 54177) (.leaf 9794))) (.node (.node (.node (.leaf 8492) (.leaf 8364)) (.leaf 8236)) (.node (.node (.node (.node (.leaf 61244) (.leaf 35780)) (.leaf 60732)) (.node (.node (.leaf 55640) (.node (.leaf 60220) (.leaf 35800))) (.leaf 55620))) (.leaf 21542)))) (.node (.node (.node (.node (.node (.leaf 61824) (.node (.node (.leaf 61952) (.leaf 62336)) (.leaf 60377))) (.node (.node (.node (.leaf 57416) (.leaf 47688)) (.leaf 37960)) (.node (.leaf 56132) (.node (.node (.node (.leaf 18376) (.leaf 9922)) (.leaf 62080)) (.leaf 62208))))) (.node (.leaf 63616) (.node (.leaf 56260) (.leaf 10050)))) (.node (.node (.leaf 54986) (.node (.leaf 34250) (.leaf 35268))) (.node (.node (.leaf 55492) (.leaf 58535)) (.leaf 10434)))) (.node (.node (.node (.node (.leaf 52310) (.node (.leaf 63104) (.leaf 47063))) (.node (.node (.node (.leaf 63232) (.leaf 37463)) (.leaf 32449)) (.leaf 9410))) (.node (.node (.node (.node (.node (.leaf 53697) (.leaf 62133)) (.node (.leaf 54102) (.leaf 62720))) (.node (.node (.leaf 54744) (.node (.leaf 62848) (.node (.leaf 33752) (.leaf 32321)))) (.node (.leaf 55748) (.leaf 62976)))) (.node (.leaf 64000) (.leaf 64128))) (.node (.node (.node (.node (.leaf 53825) (.leaf 54858)) (.leaf 59833)) (.node (.leaf 54870) (.leaf 63360))) (.node (.node (.leaf 63488) (.leaf 32577)) (.leaf 63401))))) (.node (.node (.leaf 36771) (.node (.node (.leaf 13875) (.node (.node (.leaf 16803) (.leaf 16931)) (.leaf 1971))) (.node (.leaf 7347) (.node (.leaf 12467) (.leaf 9538))))) (.node (.leaf 56739) (.leaf 55876)))))) (.node (.node (.node (.node (.node (.leaf 23514) (.leaf 35908)) (.leaf 45238)) (.node (.leaf 36675) (.leaf 50214))) (.node (.leaf 42934) (.leaf 9666))) (.node (.node (.leaf 48807) (.node (.node (.node (.leaf 34122) (.leaf 35396)) (.leaf 45111)) (.leaf 23763))) (.node (.node (.leaf 46903) (.leaf 49319)) (.leaf 10562))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 59392) (.node (.leaf 58439) (.node (.node (.leaf 59648) (.node (.node (.leaf 59520) (.leaf 60032)) (.leaf 59776))) (.node (.node (.leaf 37059) (.leaf 17219)) (.leaf 56899))))) (.leaf 49223)) (.leaf 59904)) (.node (.node (.node (.leaf 56376) (.node (.node (.leaf 52152) (.leaf 53816)) (.node (.node (.leaf 37187) (.leaf 17603)) (.leaf 57283)))) (.leaf 48967)) (.node (.node (.node (.leaf 42808) (.leaf 8780)) (.node (.node (.leaf 45880) (.leaf 43832)) (.node (.node (.leaf 33866) (.node (.leaf 44856) (.leaf 23636))) (.node (.node (.leaf 37315) (.leaf 17731)) (.leaf 47912))))) (.leaf 41400)))) (.node (.node (.node (.leaf 39591) (.node (.node (.node (.leaf 33994) (.leaf 35524)) (.leaf 34999)) (.leaf 27859))) (.leaf 36407)) (.node (.node (.node (.node (.node (.leaf 30392) (.leaf 8652)) (.leaf 18902)) (.node (.node (.node (.leaf 28856) (.node (.leaf 34616) (.leaf 27732))) (.node (.leaf 26552) (.leaf 32568))) (.leaf 38056))) (.node (.leaf 31288) (.leaf 25016))) (.node (.node (.node (.leaf 24497) (.node (.node (.node (.leaf 32673) (.leaf 32929)) (.leaf 32801)) (.leaf 28755))) (.leaf 29617)) (.node (.leaf 33057) (.leaf 5586)))))) (.node (.node (.node (.node (.node (.leaf 14008) (.node (.node (.leaf 12728) (.leaf 7608)) (.leaf 18600))) (.leaf 2104)) (.node (.leaf 10146) (.leaf 10274))) (.node (.node (.node (.node (.leaf 54081) (.leaf 54730)) (.node (.node (.leaf 62754) (.leaf 62882)) (.node (.leaf 33738) (.node (.leaf 32339) (.leaf 53715))))) (.node (.leaf 55766) (.leaf 63010))) (.leaf 59570))) (.node (.node (.leaf 63744) (.node (.node (.leaf 33610) (.leaf 35652)) (.leaf 34515))) (.leaf 63872)))) (.node (.node (.node (.node (.node (.node (.leaf 54337) (.node (.leaf 9164) (.node (.leaf 60160) (.leaf 8022)))) (.node (.leaf 58311) (.node (.node (.leaf 59989) (.leaf 60288)) (.node (.leaf 17347) (.leaf 57027))))) (.node (.leaf 44502) (.leaf 49095))) (.node (.node (.leaf 39751) (.leaf 33217)) (.node (.leaf 60416) (.leaf 60544)))) (.node (.node (.node (.node (.leaf 54465) (.node (.node (.leaf 55370) (.leaf 9036)) (.node (.leaf 60672) (.leaf 13142)))) (.node (.leaf 60928) (.node (.leaf 60800) (.node (.leaf 17475) (.leaf 57155))))) (.node (.leaf 46550) (.node (.leaf 61056) (.leaf 46295)))) (.leaf 33345))) (.node (.node (.node (.node (.node (.leaf 54593) (.node (.node (.leaf 55242) (.leaf 8908)) (.node (.leaf 61184) (.leaf 21702)))) (.node (.leaf 61312) (.node (.leaf 60501) (.leaf 61440)))) (.node (.node (.leaf 50374) (.leaf 59206)) (.leaf 44247))) (.node (.leaf 61568) (.leaf 61696))) (.node (.node (.node (.node (.node (.leaf 55114) (.leaf 6876)) (.node (.leaf 61916) (.leaf 21830))) (.node (.node (.leaf 34378) (.node (.leaf 62464) (.leaf 36292))) (.node (.node (.leaf 61653) (.leaf 62592)) (.leaf 61529)))) (.node (.leaf 50502) (.leaf 59334))) (.node (.node (.leaf 57544) (.leaf 47816)) (.node (.leaf 56004) (.node (.node (.leaf 18504) (.leaf 6994)) (.leaf 62034))))))))

theorem wits_ok :
    (candsFromSlice slice13 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice13.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice13 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk13
