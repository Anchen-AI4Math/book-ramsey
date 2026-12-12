module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk37

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 36491) (.leaf 35355)) (.node (.leaf 15960) (.leaf 11602))) (.node (.node (.leaf 36363) (.node (.leaf 35227) (.leaf 33435))) (.node (.leaf 19138) (.leaf 31131)))) (.node (.node (.node (.leaf 28745) (.node (.leaf 5578) (.node (.leaf 33291) (.node (.leaf 32779) (.node (.leaf 32523) (.leaf 32267)))))) (.node (.leaf 33035) (.node (.leaf 33163) (.node (.node (.leaf 32907) (.leaf 32651)) (.leaf 32395))))) (.node (.node (.leaf 30987) (.leaf 30859)) (.leaf 30731)))) (.node (.node (.node (.node (.node (.leaf 6602) (.leaf 39579)) (.node (.leaf 38555) (.leaf 36891))) (.leaf 36123)) (.node (.leaf 38427) (.node (.leaf 19394) (.leaf 31771)))) (.node (.node (.node (.node (.node (.leaf 39179) (.leaf 39051)) (.leaf 38923)) (.node (.leaf 35867) (.leaf 33819))) (.node (.leaf 38795) (.node (.node (.leaf 12248) (.leaf 15570)) (.leaf 34843)))) (.node (.leaf 28457) (.leaf 28841))))) (.node (.node (.node (.node (.node (.leaf 28617) (.node (.leaf 38683) (.leaf 37275))) (.node (.leaf 38338) (.node (.leaf 19010) (.leaf 32155)))) (.node (.node (.node (.leaf 39947) (.leaf 39819)) (.leaf 39691)) (.node (.node (.leaf 28361) (.leaf 39435)) (.node (.node (.leaf 39307) (.leaf 38210)) (.node (.leaf 18754) (.leaf 31387)))))) (.node (.node (.node (.leaf 29257) (.leaf 6474)) (.node (.leaf 38299) (.node (.leaf 19522) (.leaf 31643)))) (.node (.node (.node (.leaf 38027) (.node (.leaf 35739) (.leaf 33691))) (.node (.leaf 37899) (.node (.node (.leaf 18882) (.leaf 34587)) (.leaf 31259)))) (.node (.leaf 37131) (.leaf 37003))))) (.node (.leaf 36235) (.leaf 34315)))) (.node (.node (.node (.node (.node (.leaf 40331) (.node (.node (.node (.leaf 40203) (.leaf 20039)) (.node (.leaf 36763) (.leaf 13777))) (.node (.leaf 35995) (.leaf 34203)))) (.node (.node (.node (.leaf 40075) (.leaf 11863)) (.node (.leaf 36635) (.leaf 15313))) (.leaf 34075))) (.node (.node (.node (.leaf 29129) (.node (.node (.node (.leaf 6346) (.leaf 33975)) (.node (.leaf 27063) (.leaf 22711))) (.leaf 32951))) (.leaf 31515)) (.node (.node (.node (.node (.node (.node (.leaf 31544) (.leaf 25272)) (.leaf 6359)) (.node (.leaf 22968) (.leaf 33947))) (.node (.leaf 38434) (.leaf 32690))) (.node (.node (.node (.node (.node (.leaf 37771) (.leaf 37643)) (.node (.leaf 6218) (.leaf 37387))) (.node (.leaf 37515) (.leaf 599))) (.node (.leaf 35611) (.leaf 33563))) (.leaf 466))) (.node (.node (.node (.leaf 30001) (.node (.leaf 6090) (.leaf 35505))) (.node (.leaf 35483) (.leaf 22449))) (.leaf 6098))))) (.node (.node (.node (.node (.node (.leaf 14392) (.leaf 6712)) (.node (.leaf 4536) (.node (.node (.leaf 2488) (.leaf 10967)) (.node (.node (.leaf 824) (.node (.leaf 8632) (.leaf 21560))) (.leaf 16577))))) (.node (.leaf 19234) (.node (.leaf 8370) (.leaf 10674)))) (.node (.node (.leaf 29001) (.node (.node (.leaf 5962) (.leaf 34955)) (.node (.leaf 35083) (.node (.node (.leaf 34699) (.leaf 34443)) (.leaf 337))))) (.leaf 26706))) (.node (.leaf 32011) (.node (.leaf 31883) (.leaf 20295))))) (.node (.node (.node (.node (.node (.leaf 28555) (.leaf 28427)) (.leaf 28299)) (.node (.leaf 29195) (.leaf 29067))) (.node (.leaf 6730) (.node (.leaf 28939) (.node (.leaf 28811) (.leaf 28683))))) (.node (.node (.leaf 29323) (.node (.node (.leaf 29117) (.leaf 27986)) (.leaf 26813))) (.leaf 23997))))) (.node (.node (.node (.leaf 26153) (.leaf 26537)) (.node (.node (.leaf 60596) (.node (.node (.node (.leaf 26953) (.leaf 714)) (.node (.leaf 38722) (.node (.leaf 19906) (.leaf 47527)))) (.node (.leaf 52166) (.leaf 60087)))) (.node (.leaf 62520) (.leaf 62641)))) (.node (.node (.node (.node (.leaf 26825) (.node (.node (.node (.leaf 586) (.leaf 33591)) (.node (.leaf 26423) (.leaf 22583))) (.leaf 32439))) (.leaf 37799)) (.node (.node (.leaf 38562) (.leaf 32818)) (.node (.node (.node (.leaf 30257) (.node (.leaf 458) (.leaf 35633))) (.node (.leaf 37409) (.leaf 22577))) (.leaf 6226)))) (.node (.node (.leaf 19746) (.node (.leaf 8498) (.leaf 10802))) (.node (.leaf 48034) (.node (.leaf 48162) (.leaf 18247))))))

theorem wits_ok :
    (candsFromSlice slice37 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice37.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice37 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk37
