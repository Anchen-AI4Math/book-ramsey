module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk35

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.leaf 36352) (.node (.node (.leaf 30720) (.node (.leaf 30848) (.leaf 30976))) (.node (.leaf 36480) (.node (.node (.node (.node (.leaf 33152) (.leaf 32640)) (.node (.leaf 32384) (.node (.leaf 32896) (.leaf 33024)))) (.node (.node (.leaf 32256) (.node (.leaf 33280) (.node (.leaf 32768) (.leaf 5569)))) (.leaf 32512))) (.leaf 28738))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24832) (.leaf 24448)) (.node (.leaf 24704) (.leaf 25216))) (.node (.node (.node (.leaf 24576) (.leaf 20164)) (.node (.leaf 25600) (.leaf 25728))) (.node (.node (.leaf 25344) (.leaf 25856)) (.node (.leaf 24960) (.leaf 25088))))) (.leaf 25472)) (.node (.node (.node (.leaf 31104) (.leaf 31488)) (.node (.node (.leaf 20292) (.node (.leaf 31872) (.leaf 32000))) (.node (.node (.leaf 31616) (.leaf 32128)) (.node (.leaf 31232) (.leaf 31360))))) (.leaf 31744))) (.node (.node (.leaf 38441) (.node (.node (.leaf 38272) (.leaf 38313)) (.leaf 38144))) (.leaf 38400))) (.node (.node (.node (.node (.leaf 19113) (.leaf 11577)) (.node (.leaf 6073) (.leaf 441))) (.node (.node (.node (.leaf 10681) (.leaf 8377)) (.leaf 19241)) (.node (.node (.leaf 19497) (.leaf 18985)) (.node (.leaf 18857) (.leaf 18729))))) (.node (.leaf 19369) (.leaf 15545)))) (.node (.node (.node (.node (.node (.leaf 24064) (.node (.node (.node (.leaf 11354) (.node (.leaf 23424) (.leaf 15700))) (.leaf 23680)) (.node (.node (.leaf 24192) (.leaf 24320)) (.node (.node (.leaf 23808) (.leaf 23552)) (.leaf 5697))))) (.leaf 23936)) (.node (.node (.leaf 30010) (.node (.leaf 35514) (.leaf 6081))) (.node (.node (.node (.node (.leaf 27520) (.leaf 27904)) (.node (.node (.node (.leaf 5850) (.leaf 27776)) (.node (.leaf 28160) (.node (.node (.leaf 28032) (.node (.leaf 27648) (.leaf 27819))) (.leaf 5825)))) (.leaf 27691))) (.node (.leaf 27947) (.leaf 27563))) (.node (.node (.leaf 26713) (.node (.node (.node (.leaf 346) (.leaf 34432)) (.node (.leaf 35072) (.node (.node (.leaf 34688) (.leaf 34944)) (.leaf 5953)))) (.leaf 34560))) (.node (.leaf 28994) (.leaf 34816)))))) (.node (.node (.leaf 596) (.node (.node (.leaf 37504) (.leaf 37632)) (.node (.leaf 37376) (.leaf 6209)))) (.leaf 37760))) (.node (.node (.node (.node (.leaf 6356) (.leaf 25267)) (.leaf 31539)) (.node (.node (.node (.node (.leaf 14387) (.leaf 15923)) (.node (.node (.node (.node (.leaf 16586) (.leaf 10964)) (.leaf 21555)) (.node (.leaf 2483) (.node (.leaf 819) (.leaf 4531)))) (.leaf 8627))) (.node (.leaf 6707) (.leaf 12211))) (.node (.leaf 11860) (.leaf 40064)))) (.node (.node (.leaf 20036) (.leaf 40192)) (.leaf 40320)))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 22272) (.node (.leaf 23168) (.node (.node (.node (.leaf 22400) (.node (.leaf 22144) (.leaf 22912))) (.leaf 22528)) (.node (.node (.leaf 22656) (.leaf 17107)) (.leaf 22784))))) (.leaf 23296)) (.leaf 23040)) (.node (.node (.leaf 15290) (.leaf 13754)) (.node (.node (.node (.node (.leaf 26112) (.node (.node (.leaf 27392) (.node (.leaf 25984) (.leaf 26624))) (.node (.node (.leaf 26240) (.leaf 26368)) (.node (.node (.leaf 27008) (.node (.leaf 19667) (.leaf 27136))) (.leaf 27264))))) (.leaf 26496)) (.node (.leaf 26752) (.leaf 26880))) (.node (.node (.node (.leaf 33408) (.node (.node (.leaf 34304) (.leaf 32729)) (.node (.node (.leaf 22490) (.leaf 33536)) (.node (.node (.leaf 33920) (.leaf 34048)) (.leaf 34176))))) (.leaf 33664)) (.node (.leaf 28866) (.leaf 33792)))))) (.node (.node (.node (.leaf 36992) (.node (.leaf 22740) (.node (.leaf 36608) (.leaf 36736)))) (.node (.leaf 37120) (.leaf 37248))) (.leaf 36864))) (.node (.node (.node (.node (.leaf 27092) (.leaf 38656)) (.leaf 38528)) (.node (.node (.node (.node (.node (.leaf 35200) (.leaf 35328)) (.node (.leaf 36224) (.node (.node (.node (.leaf 35456) (.leaf 32980)) (.leaf 35584)) (.node (.leaf 22995) (.leaf 35968))))) (.leaf 35712)) (.node (.leaf 36096) (.leaf 35840))) (.node (.node (.leaf 39680) (.leaf 34004)) (.leaf 39552)))) (.node (.node (.leaf 6305) (.leaf 6433)) (.leaf 6561)))) (.node (.node (.node (.leaf 37888) (.leaf 38016)) (.node (.leaf 39296) (.leaf 39424))) (.node (.leaf 39808) (.leaf 39936)))) (.node (.node (.node (.node (.node (.leaf 28416) (.node (.leaf 28288) (.leaf 28544))) (.node (.node (.leaf 23989) (.leaf 27993)) (.node (.leaf 26805) (.node (.leaf 29109) (.leaf 29312))))) (.node (.node (.leaf 28672) (.node (.leaf 28928) (.leaf 6721))) (.leaf 28800))) (.node (.leaf 29056) (.leaf 29184))) (.node (.node (.node (.node (.leaf 29696) (.node (.leaf 29440) (.node (.leaf 29824) (.leaf 29568)))) (.node (.leaf 29952) (.leaf 30208))) (.node (.node (.leaf 16714) (.leaf 30080)) (.leaf 30336))) (.node (.leaf 29378) (.node (.leaf 30592) (.leaf 30464))))))) (.node (.node (.leaf 29090) (.node (.leaf 28450) (.node (.node (.leaf 29218) (.leaf 28578)) (.leaf 28322)))) (.node (.leaf 38784) (.node (.node (.leaf 38912) (.leaf 39040)) (.leaf 39168))))

theorem wits_ok :
    (candsFromSlice slice35 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice35.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice35 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk35
