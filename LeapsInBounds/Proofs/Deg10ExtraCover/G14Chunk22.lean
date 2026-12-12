module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk22

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 16395) (.leaf 16267)) (.node (.leaf 15003) (.leaf 11163))) (.node (.leaf 13467) (.leaf 12315))) (.node (.leaf 14875) (.leaf 13339))) (.node (.node (.node (.leaf 4186) (.node (.node (.leaf 10763) (.leaf 9532)) (.leaf 3537))) (.leaf 10635)) (.node (.node (.leaf 9099) (.node (.leaf 9227) (.node (.node (.leaf 8971) (.leaf 8715)) (.node (.leaf 8459) (.leaf 8203))))) (.node (.node (.leaf 8843) (.leaf 8587)) (.leaf 8331))))) (.node (.node (.node (.node (.node (.leaf 1498) (.leaf 21444)) (.node (.leaf 19739) (.leaf 17435))) (.leaf 16155)) (.node (.leaf 19227) (.leaf 14619))) (.node (.node (.node (.node (.node (.leaf 4393) (.leaf 4265)) (.leaf 4137)) (.leaf 5161)) (.node (.leaf 5417) (.leaf 4649))) (.node (.leaf 5033) (.node (.leaf 5289) (.leaf 4905)))))) (.node (.node (.node (.node (.node (.node (.leaf 5643) (.leaf 4553)) (.leaf 6155)) (.node (.node (.node (.leaf 6539) (.leaf 6411)) (.node (.leaf 6667) (.node (.node (.node (.leaf 6283) (.leaf 6027)) (.leaf 5899)) (.leaf 5771)))) (.leaf 5515))) (.node (.node (.leaf 19867) (.leaf 17691)) (.node (.leaf 19483) (.leaf 14747)))) (.node (.node (.node (.node (.node (.leaf 139) (.node (.leaf 1291) (.leaf 1163))) (.leaf 907)) (.node (.node (.leaf 651) (.node (.node (.leaf 1035) (.leaf 779)) (.node (.node (.leaf 523) (.leaf 395)) (.leaf 267)))) (.leaf 11))) (.node (.leaf 21771) (.node (.node (.node (.leaf 21643) (.leaf 21515)) (.leaf 18843)) (.leaf 13083)))) (.node (.node (.node (.leaf 20747) (.leaf 20619)) (.leaf 20491)) (.node (.node (.leaf 20363) (.leaf 18715)) (.node (.leaf 14235) (.leaf 12955)))))) (.node (.node (.node (.node (.leaf 11082) (.leaf 16340)) (.leaf 16027)) (.node (.leaf 18971) (.node (.leaf 14491) (.leaf 13211)))) (.node (.node (.node (.leaf 11675) (.node (.leaf 14107) (.leaf 12827))) (.node (.node (.node (.leaf 18443) (.leaf 18571)) (.node (.leaf 18315) (.node (.leaf 13979) (.leaf 12699)))) (.node (.node (.leaf 17291) (.leaf 17547)) (.node (.leaf 17163) (.node (.leaf 13851) (.leaf 12443)))))) (.node (.leaf 15131) (.node (.leaf 13595) (.leaf 1841))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 7051) (.leaf 6795)) (.leaf 4809)) (.node (.node (.leaf 7947) (.leaf 7819)) (.node (.leaf 8075) (.node (.node (.leaf 7691) (.node (.leaf 7563) (.leaf 7307))) (.leaf 7249))))) (.node (.leaf 7435) (.leaf 6923))) (.node (.node (.node (.node (.node (.node (.leaf 1675) (.leaf 1419)) (.node (.leaf 2827) (.leaf 2187))) (.node (.node (.node (.leaf 2955) (.leaf 2315)) (.node (.node (.leaf 2699) (.leaf 2571)) (.node (.node (.leaf 2059) (.leaf 1931)) (.leaf 1803)))) (.leaf 1547))) (.leaf 2443)) (.node (.node (.node (.leaf 22027) (.leaf 21899)) (.node (.leaf 16923) (.leaf 13649))) (.leaf 12059))) (.node (.node (.leaf 11035) (.node (.leaf 21259) (.leaf 21131))) (.node (.node (.node (.leaf 21003) (.leaf 20875)) (.node (.leaf 16795) (.leaf 15185))) (.node (.leaf 15771) (.leaf 11931)))))) (.node (.node (.node (.node (.node (.leaf 10954) (.leaf 16596)) (.node (.leaf 19611) (.leaf 17051))) (.node (.leaf 15899) (.leaf 12187))) (.leaf 14363)) (.node (.node (.node (.node (.leaf 10907) (.node (.node (.node (.leaf 20235) (.leaf 20107)) (.leaf 19979)) (.node (.leaf 15643) (.leaf 11803)))) (.node (.node (.leaf 19339) (.leaf 19083)) (.node (.leaf 15515) (.leaf 11547)))) (.node (.node (.leaf 17931) (.node (.node (.node (.node (.leaf 18187) (.leaf 18059)) (.leaf 10826)) (.leaf 17803)) (.node (.leaf 15387) (.leaf 11419)))) (.leaf 12571))) (.node (.node (.node (.leaf 16651) (.node (.leaf 10698) (.leaf 16523))) (.node (.leaf 15259) (.leaf 11291))) (.leaf 13723))))) (.node (.node (.node (.leaf 10251) (.leaf 10123)) (.node (.node (.node (.leaf 10507) (.leaf 10379)) (.leaf 9483)) (.node (.node (.node (.leaf 9995) (.leaf 9739)) (.leaf 9611)) (.node (.leaf 9355) (.leaf 8273))))) (.leaf 9867))) (.node (.node (.node (.node (.node (.leaf 4363) (.leaf 4235)) (.leaf 4107)) (.node (.leaf 5131) (.leaf 5003))) (.node (.node (.leaf 5387) (.leaf 5259)) (.node (.leaf 4875) (.leaf 4619)))) (.node (.node (.leaf 4747) (.leaf 4491)) (.leaf 2237))))) (.node (.node (.node (.leaf 50244) (.leaf 56737)) (.node (.node (.leaf 61845) (.node (.node (.leaf 61242) (.leaf 35778)) (.leaf 60730))) (.node (.node (.node (.leaf 47068) (.node (.leaf 52308) (.leaf 63109))) (.node (.node (.node (.leaf 61973) (.leaf 53702)) (.node (.leaf 62131) (.node (.leaf 54100) (.leaf 62725)))) (.node (.node (.leaf 60343) (.leaf 53830)) (.node (.leaf 59831) (.node (.leaf 54868) (.leaf 63365)))))) (.node (.leaf 16801) (.node (.leaf 16929) (.leaf 1969)))))) (.node (.node (.node (.leaf 54952) (.node (.leaf 54824) (.leaf 13905))) (.leaf 48844)) (.node (.node (.node (.node (.node (.leaf 24632) (.leaf 34216)) (.node (.leaf 23480) (.leaf 34088))) (.node (.node (.leaf 36130) (.leaf 35234)) (.node (.leaf 35874) (.leaf 35362)))) (.node (.node (.leaf 62357) (.node (.node (.node (.leaf 53958) (.leaf 8522)) (.leaf 63637)) (.node (.leaf 45268) (.leaf 45148)))) (.leaf 64005))) (.node (.node (.node (.leaf 30129) (.node (.leaf 8394) (.leaf 21572))) (.node (.leaf 36641) (.leaf 23729))) (.leaf 36769)))))) (.leaf 59703)) (.node (.node (.node (.node (.node (.leaf 55601) (.leaf 48962)) (.node (.leaf 55738) (.node (.leaf 42938) (.leaf 9671)))) (.node (.node (.leaf 22313) (.leaf 23081)) (.leaf 23337))) (.node (.node (.node (.leaf 59444) (.leaf 55628)) (.node (.leaf 60212) (.leaf 60724))) (.node (.node (.leaf 8260) (.leaf 10279)) (.node (.node (.leaf 63881) (.node (.node (.leaf 59929) (.leaf 54726)) (.node (.leaf 59575) (.leaf 63015)))) (.leaf 2097))))) (.node (.node (.node (.leaf 39586) (.leaf 36402)) (.node (.node (.leaf 25009) (.leaf 31281)) (.node (.leaf 30385) (.node (.node (.leaf 18906) (.leaf 8644)) (.leaf 35761))))) (.node (.leaf 49186) (.node (.leaf 48802) (.node (.node (.leaf 49314) (.leaf 46898)) (.leaf 10567))))))

theorem wits_ok :
    (candsFromSlice slice22 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice22.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice22 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk22
