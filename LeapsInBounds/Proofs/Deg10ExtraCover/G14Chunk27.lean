module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk27

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 31578) (.node (.leaf 38685) (.leaf 38340))) (.node (.leaf 37789) (.leaf 37277))) (.node (.leaf 19012) (.leaf 32157))) (.leaf 25885)) (.node (.node (.node (.node (.node (.leaf 25306) (.leaf 38468)) (.leaf 37661)) (.node (.leaf 30035) (.leaf 36509))) (.node (.leaf 32029) (.leaf 31005))) (.node (.leaf 25757) (.leaf 24349)))) (.node (.node (.leaf 33053) (.node (.node (.node (.leaf 6316) (.node (.leaf 6188) (.leaf 6060))) (.node (.leaf 4570) (.node (.leaf 5932) (.leaf 5548)))) (.node (.leaf 5804) (.leaf 5676)))) (.node (.node (.node (.leaf 39949) (.leaf 39821)) (.node (.node (.node (.node (.leaf 39693) (.leaf 34009)) (.node (.leaf 37405) (.node (.leaf 35539) (.leaf 36381)))) (.leaf 34973)) (.leaf 27842))) (.node (.node (.node (.node (.leaf 39437) (.leaf 39309)) (.leaf 38212)) (.node (.leaf 18756) (.leaf 31389))) (.leaf 25117))))) (.node (.node (.node (.node (.node (.leaf 40093) (.leaf 37533)) (.node (.node (.node (.leaf 2522) (.leaf 19268)) (.node (.leaf 35101) (.leaf 33309))) (.node (.leaf 31901) (.leaf 30877)))) (.node (.leaf 28226) (.node (.leaf 25629) (.leaf 24221)))) (.node (.node (.node (.node (.node (.node (.leaf 40221) (.leaf 6476)) (.leaf 38301)) (.node (.leaf 19524) (.leaf 31645))) (.leaf 25373)) (.node (.leaf 31517) (.leaf 25245))) (.node (.node (.node (.node (.leaf 20009) (.leaf 11833)) (.node (.leaf 6329) (.leaf 569))) (.node (.leaf 10937) (.leaf 20265))) (.node (.leaf 20137) (.leaf 15673))))) (.node (.node (.node (.leaf 32925) (.node (.node (.leaf 27097) (.node (.leaf 858) (.node (.leaf 34717) (.leaf 32797)))) (.node (.leaf 28098) (.leaf 23837)))) (.node (.node (.node (.node (.node (.leaf 38029) (.leaf 37901)) (.node (.node (.node (.leaf 8666) (.node (.leaf 35741) (.leaf 18884))) (.node (.leaf 34589) (.node (.leaf 33693) (.leaf 32541)))) (.leaf 31261))) (.node (.node (.leaf 30365) (.node (.node (.leaf 28829) (.leaf 27714)) (.leaf 26525))) (.leaf 24989))) (.node (.leaf 468) (.leaf 32413))) (.node (.node (.node (.node (.leaf 37133) (.node (.leaf 36749) (.leaf 36621))) (.node (.leaf 37005) (.leaf 22745))) (.node (.node (.leaf 21594) (.leaf 8404)) (.node (.leaf 34461) (.leaf 32285)))) (.node (.leaf 27805) (.leaf 23709))))) (.node (.node (.leaf 6100) (.node (.node (.node (.node (.leaf 13747) (.leaf 15283)) (.node (.node (.leaf 16547) (.leaf 10708)) (.leaf 307))) (.node (.leaf 5811) (.leaf 11315))) (.leaf 11604))) (.node (.node (.leaf 19140) (.leaf 31133)) (.leaf 24861)))))) (.node (.node (.node (.node (.leaf 15930) (.leaf 14394)) (.node (.node (.leaf 35981) (.node (.node (.leaf 36237) (.leaf 32985)) (.node (.node (.leaf 23002) (.leaf 35597)) (.node (.node (.leaf 35469) (.leaf 35341)) (.leaf 35213))))) (.node (.leaf 27677) (.leaf 23581)))) (.node (.node (.leaf 26708) (.leaf 24733)) (.node (.node (.node (.node (.leaf 34189) (.leaf 34061)) (.node (.leaf 34317) (.node (.node (.node (.leaf 33933) (.leaf 32724)) (.leaf 33549)) (.node (.leaf 22483) (.leaf 33421))))) (.node (.leaf 24605) (.leaf 23453))) (.node (.node (.leaf 33165) (.leaf 32653)) (.leaf 24477))))) (.leaf 30733))) (.node (.node (.node (.node (.node (.leaf 30221) (.leaf 30093)) (.node (.node (.leaf 29965) (.node (.leaf 16707) (.leaf 29837))) (.leaf 29709))) (.node (.leaf 29581) (.leaf 29453))) (.node (.node (.node (.node (.node (.leaf 29325) (.leaf 6732)) (.node (.node (.node (.leaf 29112) (.node (.leaf 28941) (.leaf 27988))) (.node (.leaf 26808) (.leaf 28685))) (.node (.leaf 28557) (.leaf 28429)))) (.node (.leaf 23992) (.leaf 28301))) (.node (.leaf 27917) (.leaf 27533))) (.node (.node (.node (.leaf 27277) (.leaf 27149)) (.node (.leaf 27405) (.node (.node (.node (.leaf 27021) (.leaf 26637)) (.leaf 26381)) (.node (.leaf 26323) (.leaf 26125))))) (.node (.leaf 19674) (.leaf 25997))))) (.node (.leaf 24077) (.node (.node (.leaf 22797) (.node (.node (.node (.leaf 23309) (.leaf 23181)) (.leaf 22925)) (.node (.node (.leaf 22669) (.leaf 22541)) (.node (.leaf 22413) (.leaf 22285))))) (.node (.leaf 17114) (.leaf 22157)))))

theorem wits_ok :
    (candsFromSlice slice27 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice27.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice27 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk27
