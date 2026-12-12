module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk4

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 47665) (.node (.leaf 40881) (.node (.leaf 49073) (.node (.leaf 48305) (.leaf 49585))))) (.leaf 50353)) (.node (.leaf 43347) (.node (.leaf 55985) (.node (.node (.node (.leaf 58289) (.leaf 58673)) (.leaf 51505)) (.leaf 53041))))) (.node (.node (.node (.node (.leaf 18492) (.node (.leaf 5052) (.node (.node (.leaf 17980) (.leaf 10172)) (.leaf 3921)))) (.leaf 17340)) (.node (.node (.node (.leaf 7369) (.node (.leaf 59594) (.node (.leaf 51804) (.node (.leaf 64188) (.node (.leaf 63571) (.leaf 62908)))))) (.leaf 63292)) (.node (.leaf 8102) (.node (.node (.leaf 6950) (.node (.node (.leaf 7462) (.leaf 7590)) (.leaf 4817))) (.leaf 7846))))) (.node (.node (.node (.node (.leaf 57815) (.node (.leaf 44358) (.node (.leaf 53340) (.node (.leaf 48343) (.leaf 20439))))) (.leaf 39383)) (.node (.node (.node (.leaf 57431) (.leaf 56147)) (.node (.node (.leaf 61990) (.node (.node (.leaf 47703) (.leaf 18391)) (.node (.leaf 62374) (.leaf 9937)))) (.node (.leaf 60360) (.leaf 62118)))) (.leaf 37975))) (.node (.leaf 58972) (.leaf 49884))))) (.node (.node (.node (.node (.leaf 55095) (.node (.leaf 52535) (.leaf 51511))) (.node (.node (.leaf 43356) (.node (.leaf 54327) (.leaf 53047))) (.leaf 58679))) (.node (.node (.node (.node (.leaf 21212) (.leaf 7110)) (.node (.node (.leaf 43590) (.leaf 44713)) (.node (.leaf 44585) (.node (.node (.leaf 44457) (.node (.leaf 44329) (.leaf 44073))) (.leaf 43817))))) (.node (.leaf 44201) (.leaf 43945))) (.node (.node (.leaf 7238) (.node (.node (.node (.leaf 7081) (.leaf 6825)) (.leaf 4823)) (.node (.leaf 8105) (.node (.node (.leaf 7977) (.leaf 7849)) (.leaf 7593))))) (.leaf 7721)))) (.node (.node (.node (.node (.leaf 56913) (.node (.node (.leaf 59429) (.node (.leaf 58460) (.node (.node (.leaf 59685) (.node (.leaf 59557) (.leaf 59813))) (.leaf 17233)))) (.leaf 49244))) (.node (.leaf 60069) (.leaf 37073))) (.node (.node (.leaf 57425) (.node (.leaf 61865) (.node (.node (.leaf 56156) (.leaf 9943)) (.node (.node (.leaf 62249) (.leaf 62121)) (.leaf 18385))))) (.leaf 37969))) (.node (.node (.node (.leaf 21171) (.leaf 21811)) (.node (.leaf 3927) (.node (.leaf 1203) (.leaf 5043)))) (.node (.leaf 9139) (.leaf 10163)))))) (.node (.node (.node (.node (.node (.leaf 44582) (.leaf 44710)) (.node (.node (.leaf 43686) (.leaf 43814)) (.leaf 44070))) (.node (.node (.node (.node (.leaf 56919) (.node (.leaf 49235) (.leaf 58451))) (.node (.leaf 17239) (.node (.leaf 59946) (.leaf 59818)))) (.node (.leaf 37079) (.leaf 60074))) (.node (.node (.node (.node (.leaf 20700) (.node (.node (.leaf 20691) (.leaf 48595)) (.leaf 58067))) (.node (.leaf 58076) (.leaf 48604))) (.node (.node (.leaf 50515) (.leaf 59347)) (.node (.leaf 57564) (.leaf 47836)))) (.node (.leaf 49875) (.leaf 58963))))) (.node (.node (.leaf 40887) (.leaf 49591)) (.node (.leaf 47324) (.node (.node (.node (.leaf 7366) (.leaf 51795)) (.node (.leaf 60232) (.leaf 62899))) (.leaf 63283))))) (.node (.leaf 57052) (.node (.node (.node (.leaf 57809) (.leaf 53331)) (.node (.leaf 64712) (.leaf 20433))) (.leaf 39377))))) (.node (.node (.node (.leaf 24119) (.node (.node (.leaf 34359) (.node (.leaf 27447) (.leaf 23223))) (.node (.node (.leaf 38839) (.node (.leaf 33207) (.leaf 30775))) (.leaf 39863)))) (.node (.node (.node (.leaf 7750) (.leaf 52691)) (.node (.node (.node (.leaf 43974) (.leaf 62532)) (.leaf 1111)) (.node (.leaf 45660) (.node (.node (.leaf 60616) (.leaf 64930)) (.leaf 63825))))) (.node (.leaf 38833) (.node (.leaf 36273) (.node (.node (.leaf 24113) (.node (.node (.leaf 39729) (.leaf 39857)) (.leaf 23217))) (.leaf 30769)))))) (.node (.node (.node (.node (.leaf 59217) (.leaf 54611)) (.node (.leaf 61602) (.node (.node (.leaf 55260) (.leaf 8919)) (.node (.node (.leaf 61730) (.leaf 61218)) (.leaf 21713))))) (.node (.leaf 45651) (.node (.node (.leaf 62660) (.node (.leaf 52700) (.node (.node (.leaf 64840) (.leaf 63831)) (.leaf 1105)))) (.leaf 64941)))) (.node (.node (.leaf 59223) (.leaf 55251)) (.node (.node (.node (.leaf 44230) (.leaf 61485)) (.node (.node (.leaf 54620) (.node (.leaf 50391) (.leaf 21719))) (.node (.leaf 61357) (.leaf 8913)))) (.node (.leaf 60488) (.leaf 61229))))))

theorem wits_ok :
    (candsFromSlice slice4 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice4.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice4 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk4
