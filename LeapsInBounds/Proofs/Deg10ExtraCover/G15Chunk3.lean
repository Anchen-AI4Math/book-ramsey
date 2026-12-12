module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk3

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G15
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 4505) (.leaf 4377)) (.node (.leaf 4121) (.leaf 3993))) (.leaf 4761)) (.node (.leaf 5145) (.node (.node (.leaf 5017) (.leaf 4889)) (.leaf 4633)))) (.node (.leaf 3609) (.node (.leaf 3865) (.leaf 3737)))) (.leaf 4249)) (.node (.node (.node (.node (.node (.node (.leaf 14995) (.leaf 15251)) (.node (.leaf 14227) (.node (.node (.leaf 13843) (.leaf 14099)) (.leaf 13971)))) (.node (.leaf 14739) (.node (.leaf 14611) (.leaf 14483)))) (.node (.node (.leaf 15123) (.node (.leaf 13587) (.leaf 13715))) (.leaf 14355))) (.leaf 14867)) (.node (.node (.node (.node (.node (.node (.leaf 21660) (.leaf 21788)) (.node (.leaf 21916) (.leaf 22044))) (.leaf 21779)) (.leaf 21907)) (.node (.node (.leaf 22163) (.leaf 22035)) (.leaf 21651))) (.node (.node (.node (.node (.leaf 6144) (.node (.leaf 6272) (.leaf 6784))) (.node (.leaf 7168) (.node (.leaf 7040) (.leaf 7424)))) (.node (.leaf 6912) (.leaf 7296))) (.node (.node (.leaf 6400) (.leaf 6528)) (.leaf 6656)))))) (.node (.node (.node (.node (.node (.node (.leaf 5138) (.node (.leaf 4498) (.leaf 4882))) (.node (.node (.leaf 4114) (.node (.leaf 4626) (.leaf 4754))) (.node (.node (.leaf 5010) (.leaf 3986)) (.leaf 4370)))) (.leaf 4242)) (.node (.node (.leaf 3730) (.leaf 3858)) (.leaf 3602))) (.node (.node (.node (.node (.node (.leaf 14744) (.leaf 14232)) (.node (.leaf 14616) (.leaf 14104))) (.node (.node (.leaf 15000) (.node (.leaf 14488) (.leaf 13976))) (.node (.leaf 13848) (.leaf 15256)))) (.leaf 14872)) (.node (.node (.leaf 14360) (.leaf 13720)) (.node (.leaf 13592) (.leaf 15128))))) (.node (.node (.node (.node (.leaf 21654) (.node (.node (.leaf 21782) (.leaf 21910)) (.node (.node (.leaf 21784) (.leaf 21912)) (.leaf 22038)))) (.node (.node (.leaf 21656) (.leaf 22166)) (.leaf 22040))) (.node (.node (.node (.node (.leaf 13697) (.leaf 14337)) (.leaf 14849)) (.node (.node (.leaf 13953) (.leaf 14465)) (.leaf 14977))) (.node (.node (.node (.node (.leaf 14209) (.leaf 14081)) (.node (.leaf 14721) (.leaf 14593))) (.node (.leaf 15105) (.leaf 13569))) (.node (.leaf 15233) (.leaf 13825))))) (.node (.node (.node (.leaf 3719) (.leaf 4231)) (.node (.node (.leaf 4743) (.leaf 4615)) (.node (.leaf 4103) (.leaf 3591)))) (.node (.node (.node (.leaf 5127) (.leaf 4871)) (.node (.leaf 4487) (.leaf 3847))) (.node (.node (.leaf 4359) (.leaf 3975)) (.leaf 4999))))))

theorem wits_ok :
    (candsFromU u3 trie1_lit opts0Tree_lit).zipAll (checkExtraWitness 7 [1, 1, 0] entryTree15) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp0 : u3.Mem p0) (hp1 : opts1Tree_lit.Mem p1) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromU u3 trie1_lit opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt1 (BTree.mem_flatMap hfilt2 rfl))
  exact witness_of_zipAll_tree entryTree15_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk3
