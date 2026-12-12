module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk2

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G15
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.leaf 10131) (.leaf 9875)) (.node (.node (.node (.node (.leaf 9879) (.leaf 9751)) (.leaf 9623)) (.node (.leaf 9363) (.node (.leaf 9235) (.leaf 9239)))) (.leaf 9619))) (.node (.node (.node (.leaf 10135) (.leaf 10007)) (.node (.node (.leaf 9491) (.leaf 9495)) (.leaf 9367))) (.node (.leaf 10003) (.leaf 9747)))) (.node (.node (.leaf 2451) (.node (.node (.node (.node (.leaf 2707) (.leaf 3091)) (.node (.leaf 1555) (.leaf 1683))) (.node (.leaf 1939) (.leaf 2067))) (.node (.leaf 2835) (.leaf 2963)))) (.node (.node (.node (.node (.leaf 3219) (.leaf 3475)) (.leaf 1811)) (.node (.node (.leaf 2195) (.leaf 2579)) (.leaf 2323))) (.leaf 3347)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 20883) (.leaf 20755)) (.node (.leaf 20243) (.leaf 20499))) (.node (.node (.node (.node (.leaf 21011) (.leaf 21267)) (.leaf 21139)) (.node (.leaf 19987) (.leaf 20115))) (.leaf 20627))) (.node (.node (.leaf 21395) (.leaf 21523)) (.leaf 20371))) (.node (.node (.node (.node (.node (.leaf 18560) (.leaf 19072)) (.leaf 18688)) (.leaf 19200)) (.node (.node (.node (.leaf 19840) (.leaf 19456)) (.leaf 19584)) (.leaf 19712))) (.node (.node (.leaf 18304) (.node (.leaf 18432) (.leaf 18816))) (.node (.leaf 18944) (.leaf 19328))))) (.node (.node (.node (.node (.leaf 4499) (.leaf 4243)) (.node (.leaf 3731) (.leaf 3859))) (.node (.node (.node (.node (.leaf 4883) (.node (.leaf 4627) (.leaf 5011))) (.leaf 3603)) (.node (.leaf 3987) (.leaf 4115))) (.leaf 4755))) (.node (.leaf 5139) (.leaf 4371)))) (.node (.node (.node (.node (.node (.leaf 1427) (.leaf 1299)) (.node (.leaf 531) (.leaf 787))) (.node (.node (.leaf 275) (.node (.leaf 19) (.leaf 147))) (.node (.leaf 1043) (.leaf 915)))) (.node (.node (.leaf 659) (.leaf 1171)) (.leaf 403))) (.node (.node (.node (.node (.leaf 6035) (.leaf 5273)) (.node (.node (.node (.leaf 5785) (.leaf 5657)) (.leaf 5401)) (.node (.leaf 5523) (.leaf 5395)))) (.node (.node (.node (.node (.leaf 6041) (.leaf 5913)) (.leaf 5529)) (.node (.leaf 5907) (.node (.leaf 5651) (.leaf 5779)))) (.leaf 5267))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 18841) (.node (.leaf 19865) (.leaf 19481))) (.node (.leaf 18457) (.leaf 18329))) (.node (.node (.leaf 19097) (.node (.leaf 18713) (.leaf 18585))) (.leaf 19737))) (.node (.node (.leaf 19225) (.node (.leaf 19353) (.leaf 18969))) (.leaf 19609))) (.node (.node (.node (.node (.leaf 22931) (.leaf 23065)) (.node (.leaf 22547) (.node (.leaf 22681) (.node (.leaf 22425) (.leaf 22297))))) (.node (.node (.node (.leaf 22937) (.leaf 22809)) (.node (.leaf 22291) (.leaf 22419))) (.leaf 22803))) (.node (.leaf 22675) (.leaf 23059)))) (.node (.node (.node (.leaf 19219) (.node (.leaf 18963) (.leaf 19347))) (.node (.node (.node (.node (.leaf 19475) (.leaf 19603)) (.leaf 19731)) (.node (.leaf 18579) (.leaf 18707))) (.leaf 18323))) (.node (.node (.leaf 19859) (.leaf 19091)) (.node (.leaf 18451) (.leaf 18835))))) (.node (.node (.node (.leaf 8083) (.leaf 8467)) (.node (.node (.node (.leaf 8595) (.leaf 8851)) (.node (.leaf 8723) (.leaf 8979))) (.node (.leaf 7571) (.leaf 7699)))) (.node (.node (.leaf 9107) (.node (.node (.leaf 7827) (.leaf 8211)) (.leaf 7955))) (.leaf 8339)))) (.node (.node (.node (.leaf 6809) (.node (.node (.leaf 6425) (.leaf 6297)) (.leaf 6169))) (.node (.node (.leaf 7321) (.leaf 6937)) (.leaf 6681))) (.node (.node (.node (.leaf 7449) (.leaf 7193)) (.leaf 7065)) (.leaf 6553)))) (.node (.node (.node (.node (.node (.leaf 9113) (.leaf 8601)) (.leaf 8345)) (.node (.node (.leaf 8217) (.node (.leaf 7961) (.leaf 7833))) (.node (.leaf 7705) (.leaf 7577)))) (.node (.leaf 8985) (.leaf 8729))) (.node (.node (.leaf 8857) (.leaf 8473)) (.leaf 8089)))) (.node (.node (.node (.node (.node (.leaf 6419) (.leaf 6547)) (.leaf 6675)) (.node (.node (.leaf 7187) (.node (.leaf 7059) (.leaf 7443))) (.node (.leaf 6931) (.leaf 7315)))) (.leaf 6163)) (.node (.leaf 6291) (.leaf 6803)))))))

theorem wits_ok :
    (candsFromU u2 trie1_lit opts0Tree_lit).zipAll (checkExtraWitness 7 [1, 1, 0] entryTree15) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp0 : u2.Mem p0) (hp1 : opts1Tree_lit.Mem p1) (hp2 : opts0Tree_lit.Mem p2)
    (hle01 : p0 ≤ p1) (h01 : interCount14 p0 p1 ≤ 1)
    (h02 : interCount14 p0 p2 + 12 ≤ bitCount14 p0 + bitCount14 p2)
    (h12 : interCount14 p1 p2 + 12 ≤ bitCount14 p1 + bitCount14 p2)
    (hdeg : maxColDegOK 7 [p0, p1, p2] = true) :
    ∃ aut ∈ autList 7, ∃ ep ∈ epList [1, 1, 0], ∃ M,
      (15, M) ∈ allEntries ∧
      M = combinedMasks 7 aut.2.2 (ep.map fun j => [p0, p1, p2].getD j 0) := by
  have hq : (queryTrieBT (bitsOfPws pws14 p0) trie1_lit 1).Mem p1 := by
    rw [← trie1_eq]
    exact mem_queryTrieBT_of_interCount14 hp1 h01
  have h01' : interPop14Fast p0 p1 ≤ 1 := by
    rw [interPop14Fast_eq]; exact h01
  have hfilt1 : ((queryTrieBT (bitsOfPws pws14 p0) trie1_lit 1).filter
      fun p1 => decide (p0 ≤ p1) && decide (interPop14Fast p0 p1 ≤ 1)).Mem p1 :=
    BTree.mem_filter hq (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hle01, h01'⟩)
  have h02' : interPop14Fast p0 p2 + 12 ≤ pop14Fast p0 + pop14Fast p2 := by
    rw [interPop14Fast_eq, pop14Fast_eq, pop14Fast_eq]; exact h02
  have h12' : interPop14Fast p1 p2 + 12 ≤ pop14Fast p1 + pop14Fast p2 := by
    rw [interPop14Fast_eq, pop14Fast_eq, pop14Fast_eq]; exact h12
  have hfilt2 : (opts0Tree_lit.filter fun p2 =>
      decide (interPop14Fast p0 p2 + 12 ≤ pop14Fast p0 + pop14Fast p2) &&
      decide (interPop14Fast p1 p2 + 12 ≤ pop14Fast p1 + pop14Fast p2) &&
      maxColDegOK 7 [p0, p1, p2]).Mem p2 :=
    BTree.mem_filter hp2 (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h02', h12'⟩, hdeg⟩)
  have hm : (candsFromU u2 trie1_lit opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt1 (BTree.mem_flatMap hfilt2 rfl))
  exact witness_of_zipAll_tree entryTree15_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk2
