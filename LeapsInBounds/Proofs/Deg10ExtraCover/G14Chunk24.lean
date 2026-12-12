module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk24

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 45729) (.node (.leaf 45985) (.leaf 45857))) (.node (.leaf 40497) (.node (.leaf 46241) (.node (.leaf 46113) (.leaf 46369))))) (.leaf 46497)) (.node (.node (.node (.node (.leaf 19772) (.leaf 19260)) (.node (.node (.leaf 5180) (.node (.leaf 10300) (.leaf 3281))) (.leaf 17468))) (.node (.node (.leaf 12489) (.node (.leaf 51932) (.node (.leaf 63443) (.leaf 63036)))) (.node (.node (.leaf 2470) (.leaf 2598)) (.node (.node (.leaf 2086) (.leaf 2214)) (.leaf 2342))))) (.node (.node (.node (.node (.leaf 65354) (.leaf 57943)) (.node (.leaf 41670) (.node (.leaf 53468) (.node (.leaf 48471) (.leaf 20567))))) (.leaf 39511)) (.node (.leaf 65174) (.node (.leaf 59100) (.leaf 50012)))))) (.node (.node (.node (.node (.leaf 64601) (.node (.leaf 61143) (.node (.node (.node (.leaf 61000) (.leaf 65542)) (.leaf 61009)) (.leaf 65450)))) (.node (.leaf 51639) (.node (.node (.leaf 43484) (.node (.leaf 54455) (.leaf 53175))) (.leaf 58807)))) (.node (.node (.node (.node (.leaf 21340) (.leaf 1734)) (.node (.node (.leaf 41286) (.leaf 46761)) (.node (.leaf 46633) (.node (.node (.leaf 46505) (.node (.leaf 46377) (.leaf 46121))) (.leaf 45865))))) (.node (.leaf 46249) (.leaf 45993))) (.node (.node (.node (.leaf 1862) (.leaf 57)) (.node (.node (.leaf 12329) (.leaf 4951)) (.node (.leaf 13225) (.node (.node (.leaf 13097) (.leaf 12969)) (.leaf 12713))))) (.leaf 12841)))) (.node (.node (.node (.node (.node (.node (.leaf 47191) (.leaf 17879)) (.node (.leaf 64087) (.leaf 12609))) (.node (.leaf 60872) (.leaf 63681))) (.leaf 37591)) (.node (.node (.node (.node (.leaf 58588) (.node (.node (.leaf 63029) (.leaf 63447)) (.leaf 12481))) (.leaf 49372)) (.node (.node (.leaf 57692) (.node (.leaf 63191) (.leaf 12865))) (.leaf 48220))) (.node (.node (.leaf 56284) (.leaf 10071)) (.node (.leaf 62807) (.leaf 12737))))) (.node (.node (.leaf 25651) (.leaf 31923)) (.node (.node (.leaf 21043) (.node (.leaf 4019) (.leaf 4915))) (.node (.leaf 9011) (.leaf 10035))))))) (.node (.node (.node (.node (.node (.node (.leaf 41126) (.node (.node (.leaf 40147) (.leaf 41766)) (.leaf 41894))) (.node (.leaf 41382) (.leaf 41510))) (.node (.node (.node (.leaf 20828) (.node (.leaf 65226) (.node (.leaf 64330) (.node (.node (.leaf 39507) (.node (.leaf 20563) (.leaf 48467))) (.leaf 57939))))) (.node (.leaf 58204) (.leaf 48732))) (.node (.leaf 65302) (.node (.leaf 65092) (.node (.node (.leaf 40019) (.leaf 49747)) (.leaf 58835)))))) (.node (.node (.node (.leaf 45495) (.node (.leaf 24275) (.leaf 41043))) (.leaf 49719)) (.node (.node (.node (.leaf 1990) (.node (.leaf 63923) (.node (.leaf 23379) (.leaf 51667)))) (.node (.leaf 60744) (.leaf 62771))) (.leaf 63155)))) (.node (.leaf 57180) (.node (.node (.leaf 65430) (.node (.leaf 30931) (.leaf 53203))) (.leaf 12993)))) (.node (.node (.node (.node (.node (.leaf 46657) (.node (.node (.leaf 16220) (.node (.leaf 49333) (.leaf 1606))) (.node (.leaf 48693) (.leaf 49973)))) (.node (.node (.leaf 42165) (.leaf 40537)) (.node (.leaf 38995) (.leaf 43445)))) (.leaf 13249)) (.node (.leaf 31959) (.leaf 48181))) (.node (.node (.node (.node (.leaf 46785) (.node (.node (.leaf 14684) (.node (.leaf 58549) (.leaf 2758))) (.node (.leaf 58165) (.leaf 59061)))) (.node (.leaf 51893) (.leaf 52789))) (.node (.node (.leaf 42054) (.leaf 53429)) (.node (.leaf 55349) (.leaf 56245)))) (.node (.leaf 25687) (.node (.leaf 57141) (.leaf 57653))))))) (.node (.node (.node (.leaf 35127) (.node (.leaf 28243) (.leaf 24247))) (.node (.leaf 23351) (.node (.node (.leaf 38967) (.node (.leaf 33335) (.leaf 30903))) (.leaf 39991)))) (.node (.node (.node (.leaf 61090) (.node (.leaf 33363) (.leaf 54483))) (.node (.node (.leaf 55388) (.leaf 9047)) (.node (.leaf 60706) (.leaf 13121)))) (.node (.node (.leaf 35155) (.leaf 45523)) (.node (.node (.leaf 52828) (.node (.leaf 63959) (.leaf 81))) (.leaf 65069)))))) (.node (.node (.node (.leaf 51383) (.node (.node (.leaf 43100) (.node (.leaf 50840) (.leaf 52919))) (.leaf 56456))) (.node (.node (.node (.node (.leaf 52360) (.node (.leaf 52232) (.leaf 14145))) (.leaf 48092)) (.node (.node (.leaf 54152) (.leaf 9815)) (.node (.leaf 54024) (.leaf 14017)))) (.node (.node (.leaf 25779) (.leaf 32051)) (.node (.node (.leaf 3799) (.leaf 5299)) (.node (.leaf 9267) (.leaf 10419)))))) (.node (.node (.node (.leaf 45367) (.node (.leaf 24403) (.leaf 40759))) (.leaf 49463)) (.node (.leaf 51080) (.node (.node (.leaf 31059) (.leaf 53587)) (.leaf 14273)))))

theorem wits_ok :
    (candsFromSlice slice24 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice24.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice24 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk24
