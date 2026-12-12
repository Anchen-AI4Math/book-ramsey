module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk8

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 42545) (.leaf 16068)) (.node (.leaf 41265) (.leaf 16088))) (.leaf 46859)) (.node (.node (.node (.node (.leaf 3162) (.leaf 5430)) (.leaf 10550)) (.node (.leaf 18230) (.leaf 4433))) (.leaf 20278))) (.node (.node (.node (.node (.node (.leaf 1626) (.leaf 16196)) (.leaf 49307)) (.leaf 48155)) (.leaf 31938)) (.node (.node (.node (.node (.leaf 12106) (.leaf 14916)) (.leaf 48795)) (.leaf 48027)) (.node (.leaf 32066) (.leaf 46747))))) (.node (.node (.node (.node (.node (.leaf 39222) (.node (.leaf 37814) (.leaf 37302))) (.node (.node (.node (.leaf 25910) (.leaf 32182)) (.node (.node (.node (.leaf 38360) (.leaf 31554)) (.leaf 38710)) (.leaf 28625))) (.leaf 19032))) (.node (.leaf 47542) (.leaf 31682))) (.node (.node (.node (.node (.leaf 50443) (.leaf 50187)) (.leaf 16855)) (.node (.node (.node (.leaf 50315) (.leaf 36695)) (.leaf 31298)) (.node (.leaf 46491) (.leaf 45211)))) (.node (.node (.node (.node (.node (.leaf 49931) (.leaf 49803)) (.node (.leaf 49675) (.leaf 49419))) (.node (.leaf 49547) (.leaf 46363))) (.node (.node (.leaf 49163) (.leaf 48907)) (.node (.leaf 49035) (.leaf 46235)))) (.node (.node (.node (.leaf 48651) (.leaf 48523)) (.leaf 48395)) (.node (.node (.leaf 48267) (.leaf 31426)) (.leaf 46107)))))) (.node (.node (.node (.node (.leaf 11978) (.leaf 15044)) (.node (.leaf 32194) (.leaf 46619))) (.node (.leaf 15172) (.leaf 21287))) (.node (.node (.leaf 45979) (.node (.node (.node (.leaf 17750) (.leaf 47755)) (.leaf 47883)) (.node (.leaf 47627) (.node (.leaf 45851) (.leaf 44827))))) (.leaf 1713))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 43601) (.leaf 44683)) (.node (.node (.leaf 44427) (.node (.node (.leaf 44299) (.leaf 44171)) (.leaf 44043))) (.node (.node (.leaf 44555) (.leaf 21191)) (.node (.node (.leaf 43915) (.leaf 43787)) (.leaf 7121))))) (.leaf 43659)) (.node (.node (.node (.node (.node (.node (.leaf 41227) (.leaf 3030)) (.node (.leaf 42123) (.leaf 41867))) (.node (.node (.leaf 42326) (.node (.leaf 41611) (.leaf 41483))) (.node (.node (.leaf 41995) (.node (.leaf 41739) (.leaf 21063))) (.node (.leaf 41355) (.leaf 12369))))) (.node (.leaf 40135) (.leaf 41099))) (.node (.leaf 50571) (.node (.node (.leaf 50699) (.node (.leaf 50119) (.leaf 20935))) (.leaf 13521)))) (.node (.node (.leaf 46648) (.leaf 44600)) (.node (.node (.node (.leaf 41784) (.leaf 50059)) (.leaf 11991)) (.leaf 15057))))) (.node (.node (.node (.node (.leaf 11850) (.leaf 15300)) (.leaf 34103)) (.leaf 27191)) (.node (.node (.node (.node (.leaf 19542) (.node (.node (.leaf 31672) (.leaf 25400)) (.node (.leaf 40248) (.leaf 6487)))) (.node (.leaf 31778) (.leaf 31138))) (.node (.node (.node (.leaf 19926) (.leaf 47243)) (.node (.node (.node (.leaf 47499) (.leaf 47371)) (.node (.leaf 11722) (.leaf 46987))) (.node (.leaf 47115) (.leaf 727)))) (.leaf 45723))) (.node (.leaf 29873) (.node (.node (.leaf 11594) (.leaf 15940)) (.leaf 35377)))))) (.node (.node (.node (.leaf 14520) (.node (.leaf 13240) (.leaf 8120))) (.node (.node (.leaf 4664) (.node (.leaf 9656) (.leaf 3412))) (.node (.node (.node (.leaf 2616) (.leaf 21944)) (.leaf 11095)) (.node (.node (.leaf 952) (.leaf 8760)) (.leaf 16321))))) (.node (.node (.leaf 45579) (.node (.node (.node (.leaf 11466) (.leaf 15428)) (.leaf 45067)) (.node (.node (.leaf 45451) (.leaf 45323)) (.node (.leaf 44939) (.leaf 209))))) (.leaf 26066)))) (.node (.node (.node (.node (.node (.node (.leaf 42507) (.leaf 42379)) (.leaf 14806)) (.node (.node (.leaf 43403) (.leaf 43275)) (.leaf 43019))) (.node (.leaf 42891) (.node (.leaf 43147) (.node (.leaf 42763) (.leaf 16449))))) (.node (.leaf 42635) (.leaf 36545))) (.node (.node (.node (.node (.leaf 39213) (.leaf 39085)) (.node (.leaf 38957) (.leaf 38829))) (.node (.node (.leaf 12234) (.node (.leaf 35901) (.leaf 15556))) (.node (.leaf 34877) (.leaf 33853)))) (.node (.leaf 30525) (.node (.node (.leaf 29245) (.leaf 27602)) (.leaf 26941))))))

theorem wits_ok :
    (candsFromSlice slice8 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice8.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice8 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk8
