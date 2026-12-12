module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk10

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G15
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.leaf 19589) (.leaf 19717)) (.node (.node (.leaf 19333) (.node (.node (.leaf 18565) (.leaf 19077)) (.leaf 18693))) (.leaf 19205))) (.node (.node (.node (.leaf 19845) (.leaf 19461)) (.node (.leaf 18309) (.leaf 18437))) (.node (.leaf 18821) (.leaf 18949)))) (.node (.node (.node (.node (.leaf 22795) (.node (.node (.leaf 22277) (.leaf 22661)) (.leaf 22405))) (.node (.node (.node (.leaf 22667) (.node (.leaf 22283) (.leaf 22789))) (.leaf 22917)) (.node (.leaf 23045) (.leaf 23051)))) (.node (.node (.leaf 22923) (.leaf 22533)) (.leaf 22411))) (.node (.node (.node (.node (.node (.leaf 19083) (.node (.leaf 18699) (.leaf 18571))) (.node (.node (.leaf 18443) (.leaf 18315)) (.node (.leaf 19339) (.node (.leaf 18955) (.leaf 18827))))) (.node (.node (.leaf 19723) (.leaf 19595)) (.node (.leaf 19851) (.leaf 19467)))) (.leaf 19211)) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2571) (.leaf 2187)) (.leaf 1931)) (.node (.leaf 3339) (.node (.leaf 2955) (.leaf 2827)))) (.node (.node (.leaf 3467) (.leaf 3083)) (.node (.leaf 3211) (.leaf 2699)))) (.node (.node (.leaf 1803) (.node (.leaf 1675) (.leaf 1547))) (.node (.node (.leaf 2443) (.leaf 2315)) (.leaf 2059)))) (.node (.node (.node (.node (.leaf 4363) (.leaf 3979)) (.leaf 4747)) (.node (.node (.leaf 5131) (.node (.leaf 5003) (.leaf 4875))) (.leaf 4619))) (.node (.node (.leaf 3595) (.node (.node (.leaf 4491) (.leaf 4235)) (.leaf 4107))) (.node (.leaf 3851) (.leaf 3723))))) (.node (.node (.node (.node (.node (.leaf 5125) (.leaf 4869)) (.leaf 4997)) (.node (.leaf 3845) (.leaf 3589))) (.node (.node (.leaf 3973) (.leaf 4357)) (.node (.node (.leaf 4485) (.leaf 4101)) (.leaf 4229)))) (.node (.node (.leaf 4741) (.leaf 4613)) (.leaf 3717)))) (.node (.node (.node (.node (.node (.node (.leaf 5899) (.leaf 5771)) (.leaf 5643)) (.node (.leaf 5515) (.leaf 5387))) (.leaf 5259)) (.node (.node (.node (.leaf 5509) (.leaf 5893)) (.node (.leaf 5637) (.node (.leaf 5381) (.leaf 5765)))) (.leaf 6021))) (.node (.leaf 6027) (.leaf 5253)))) (.node (.node (.node (.node (.leaf 3461) (.leaf 3077)) (.node (.node (.leaf 1541) (.leaf 1797)) (.leaf 1669))) (.node (.node (.leaf 2181) (.node (.leaf 1925) (.leaf 2565))) (.node (.node (.leaf 2309) (.leaf 2053)) (.leaf 2437)))) (.node (.node (.node (.leaf 3333) (.leaf 2821)) (.leaf 2949)) (.node (.leaf 3205) (.leaf 2693))))) (.node (.node (.node (.node (.leaf 773) (.leaf 261)) (.node (.node (.leaf 5) (.leaf 645)) (.leaf 133))) (.node (.node (.leaf 1413) (.leaf 1029)) (.node (.node (.leaf 1157) (.leaf 901)) (.leaf 1285)))) (.node (.leaf 389) (.leaf 517)))) (.node (.node (.node (.leaf 651) (.node (.node (.leaf 267) (.leaf 139)) (.leaf 11))) (.node (.node (.leaf 1419) (.node (.leaf 1291) (.leaf 1163))) (.node (.leaf 1035) (.leaf 907)))) (.node (.leaf 779) (.node (.leaf 523) (.leaf 395)))))))

theorem wits_ok :
    (candsFromU u10 trie1_lit opts0Tree_lit).zipAll (checkExtraWitness 7 [1, 1, 0] entryTree15) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp0 : u10.Mem p0) (hp1 : opts1Tree_lit.Mem p1) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromU u10 trie1_lit opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt1 (BTree.mem_flatMap hfilt2 rfl))
  exact witness_of_zipAll_tree entryTree15_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk10
