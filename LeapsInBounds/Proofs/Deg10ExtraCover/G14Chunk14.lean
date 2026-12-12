module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk14

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.leaf 30660) (.leaf 43219)) (.node (.leaf 43076) (.node (.leaf 52882) (.leaf 50865)))) (.node (.node (.leaf 4284) (.node (.node (.node (.node (.leaf 55170) (.leaf 13897)) (.leaf 30404)) (.node (.node (.leaf 54658) (.node (.node (.leaf 55298) (.leaf 51036)) (.leaf 54786))) (.leaf 42820))) (.leaf 21926))) (.node (.node (.node (.node (.leaf 56962) (.leaf 57218)) (.leaf 55891)) (.node (.node (.leaf 51158) (.node (.leaf 57090) (.node (.leaf 47959) (.leaf 18647)))) (.leaf 53650))) (.leaf 38103)))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 55058) (.leaf 56850)) (.node (.leaf 55954) (.leaf 58258))) (.node (.node (.node (.leaf 57362) (.leaf 57746)) (.leaf 59154)) (.node (.leaf 43332) (.node (.node (.leaf 58642) (.leaf 53010)) (.leaf 54290))))) (.node (.leaf 51474) (.leaf 52498))) (.node (.leaf 43460) (.node (.leaf 53138) (.leaf 54418)))) (.node (.leaf 29764) (.node (.node (.leaf 42436) (.leaf 42460)) (.leaf 53522)))) (.node (.node (.leaf 13609) (.node (.node (.node (.leaf 13481) (.leaf 13353)) (.node (.leaf 14633) (.leaf 5335))) (.node (.node (.leaf 14761) (.leaf 14505)) (.node (.leaf 14249) (.leaf 13993))))) (.leaf 14121))) (.node (.node (.node (.node (.node (.node (.node (.leaf 24875) (.leaf 24491)) (.leaf 25515)) (.node (.node (.node (.node (.leaf 25899) (.leaf 25771)) (.leaf 25131)) (.node (.node (.leaf 25643) (.node (.leaf 25387) (.leaf 20183))) (.leaf 25003))) (.leaf 24619))) (.node (.leaf 25259) (.leaf 24747))) (.node (.node (.node (.leaf 52438) (.node (.leaf 57602) (.node (.leaf 47447) (.leaf 18135)))) (.leaf 53906)) (.leaf 37719))) (.node (.node (.node (.leaf 55810) (.leaf 56066)) (.node (.node (.node (.leaf 54230) (.leaf 55554)) (.node (.node (.leaf 56194) (.leaf 55426)) (.leaf 55682))) (.node (.leaf 42948) (.leaf 46924)))) (.node (.node (.leaf 56385) (.leaf 58370)) (.node (.leaf 54998) (.node (.node (.leaf 58498) (.leaf 55516)) (.leaf 10455)))))) (.node (.node (.node (.node (.node (.leaf 20915) (.leaf 22067)) (.node (.leaf 2739) (.leaf 3763))) (.leaf 9779)) (.node (.leaf 50739) (.leaf 42035))) (.node (.leaf 56578) (.leaf 43204)))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 22332) (.node (.node (.leaf 29756) (.leaf 14409)) (.node (.node (.leaf 36396) (.leaf 35260)) (.node (.node (.leaf 19155) (.leaf 31164)) (.leaf 24892))))) (.node (.leaf 28476) (.node (.leaf 33468) (.leaf 26172)))) (.node (.node (.node (.node (.leaf 22838) (.node (.leaf 13769) (.node (.node (.node (.leaf 27318) (.leaf 29366)) (.node (.leaf 33078) (.leaf 34230))) (.node (.node (.leaf 20051) (.leaf 40230)) (.leaf 40358))))) (.leaf 36790)) (.leaf 36022)) (.node (.leaf 30532) (.node (.leaf 50131) (.leaf 50598))))) (.node (.node (.node (.node (.node (.leaf 57474) (.leaf 57303)) (.node (.leaf 48979) (.leaf 56338))) (.node (.leaf 17623) (.leaf 53778))) (.node (.leaf 37207) (.leaf 52114))) (.node (.node (.node (.leaf 57858) (.leaf 57986)) (.node (.leaf 29508) (.node (.leaf 49491) (.leaf 56466)))) (.leaf 58114)))) (.node (.node (.node (.node (.leaf 29892) (.leaf 40787)) (.leaf 42564)) (.node (.leaf 16695) (.leaf 16439))) (.node (.node (.node (.leaf 16982) (.node (.leaf 59266) (.node (.leaf 29636) (.leaf 51411)))) (.node (.leaf 56790) (.leaf 54034))) (.leaf 52242)))) (.node (.node (.node (.node (.leaf 56513) (.node (.node (.leaf 58754) (.leaf 58882)) (.leaf 52947))) (.leaf 59010)) (.node (.leaf 53250) (.leaf 53378))) (.node (.leaf 54530) (.leaf 30148)))) (.node (.node (.node (.node (.node (.node (.leaf 40373) (.node (.leaf 39605) (.leaf 6614))) (.node (.leaf 25525) (.node (.leaf 23093) (.leaf 30645)))) (.node (.node (.leaf 31797) (.leaf 19415)) (.leaf 36149))) (.node (.leaf 38453) (.node (.leaf 36917) (.leaf 38581)))) (.node (.node (.node (.node (.leaf 50613) (.node (.node (.leaf 14940) (.node (.leaf 48821) (.leaf 12118))) (.leaf 50229))) (.node (.node (.leaf 41909) (.leaf 44725)) (.leaf 43061))) (.leaf 46773)) (.node (.leaf 32087) (.leaf 48053)))) (.node (.node (.node (.node (.leaf 56641) (.node (.node (.leaf 13404) (.node (.leaf 54930) (.leaf 22086))) (.leaf 56722))) (.leaf 51253)) (.node (.node (.leaf 50758) (.leaf 56629)) (.leaf 54162))) (.node (.leaf 25815) (.node (.leaf 51090) (.leaf 52370))))))) (.node (.node (.node (.leaf 30020) (.leaf 24375)) (.node (.node (.leaf 36535) (.leaf 39095)) (.leaf 31031))) (.node (.node (.node (.leaf 51330) (.node (.node (.leaf 51586) (.leaf 51714)) (.leaf 50818))) (.node (.leaf 51202) (.node (.node (.leaf 51842) (.leaf 50946)) (.leaf 9303)))) (.node (.node (.leaf 52610) (.node (.leaf 30276) (.leaf 45395))) (.node (.node (.leaf 52738) (.leaf 51970)) (.leaf 42692)))))

theorem wits_ok :
    (candsFromSlice slice14 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice14.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice14 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk14
