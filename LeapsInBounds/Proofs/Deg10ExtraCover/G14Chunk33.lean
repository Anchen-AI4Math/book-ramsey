module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G14Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk33

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G14
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 8832) (.leaf 8320)) (.leaf 8576)) (.node (.node (.leaf 8192) (.node (.node (.leaf 8960) (.leaf 9216)) (.leaf 8448))) (.leaf 8704))) (.leaf 9088)) (.node (.node (.leaf 10624) (.node (.leaf 10880) (.leaf 11008))) (.node (.node (.leaf 3546) (.leaf 9526)) (.node (.leaf 10752) (.leaf 4177))))) (.node (.leaf 16384) (.leaf 16256))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1408) (.leaf 1664)) (.leaf 2432)) (.node (.node (.node (.leaf 1536) (.leaf 2688)) (.node (.leaf 1792) (.leaf 1920))) (.node (.node (.leaf 2560) (.leaf 2944)) (.node (.leaf 2048) (.leaf 2304))))) (.node (.leaf 2816) (.leaf 2176))) (.node (.node (.node (.node (.node (.leaf 6784) (.leaf 7040)) (.node (.leaf 6912) (.leaf 7424))) (.node (.node (.node (.leaf 7168) (.leaf 7296)) (.leaf 7680)) (.node (.leaf 8064) (.node (.node (.leaf 7552) (.leaf 7808)) (.leaf 7936))))) (.leaf 4802)) (.node (.node (.node (.leaf 12288) (.leaf 12544)) (.node (.node (.node (.leaf 1882) (.leaf 12416)) (.leaf 12800)) (.node (.leaf 13184) (.node (.node (.leaf 12672) (.leaf 12928)) (.leaf 13056))))) (.leaf 4930)))) (.node (.node (.node (.node (.leaf 13312) (.leaf 13440)) (.node (.leaf 13696) (.leaf 14336))) (.node (.node (.node (.leaf 13568) (.leaf 13824)) (.leaf 14080)) (.node (.node (.leaf 14464) (.leaf 14720)) (.node (.leaf 13952) (.leaf 14208))))) (.node (.leaf 14592) (.leaf 5314)))) (.node (.node (.node (.leaf 19072) (.leaf 19328)) (.node (.node (.leaf 18944) (.leaf 19456)) (.node (.leaf 18688) (.leaf 18816)))) (.leaf 19200))) (.node (.node (.node (.node (.leaf 16640) (.leaf 16512)) (.leaf 10689)) (.node (.node (.node (.node (.node (.leaf 3200) (.leaf 3840)) (.node (.node (.node (.node (.leaf 3072) (.leaf 3712)) (.leaf 3456)) (.node (.node (.node (.leaf 3968) (.leaf 3755)) (.leaf 3328)) (.node (.leaf 3584) (.leaf 3499)))) (.node (.leaf 3371) (.leaf 3115)))) (.node (.leaf 3883) (.leaf 3243))) (.node (.node (.leaf 9856) (.node (.node (.node (.leaf 9728) (.leaf 8282)) (.node (.node (.leaf 9984) (.leaf 10368)) (.node (.leaf 9344) (.leaf 9472)))) (.node (.leaf 9600) (.leaf 10496)))) (.node (.leaf 10112) (.leaf 10240)))) (.node (.node (.node (.node (.leaf 17792) (.leaf 18048)) (.leaf 10817)) (.leaf 18176)) (.leaf 17920)))) (.node (.node (.node (.node (.leaf 19968) (.leaf 20096)) (.leaf 20224)) (.node (.node (.leaf 20864) (.leaf 20992)) (.node (.leaf 21120) (.leaf 21248)))) (.node (.leaf 22016) (.leaf 21888)))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 128) (.node (.node (.node (.leaf 0) (.leaf 1024)) (.leaf 384)) (.node (.node (.leaf 256) (.leaf 768)) (.node (.leaf 512) (.leaf 640))))) (.leaf 896)) (.node (.leaf 1152) (.leaf 1280))) (.node (.node (.node (.node (.leaf 5632) (.node (.leaf 6016) (.node (.node (.node (.leaf 5760) (.leaf 6656)) (.node (.leaf 5504) (.leaf 5888))) (.node (.node (.leaf 6272) (.leaf 6400)) (.leaf 6528))))) (.leaf 6144)) (.leaf 4546)) (.node (.node (.node (.leaf 11136) (.node (.leaf 11520) (.node (.node (.node (.leaf 11264) (.leaf 12160)) (.leaf 11392)) (.node (.node (.leaf 11776) (.leaf 11904)) (.leaf 12032))))) (.leaf 11648)) (.leaf 4674)))) (.node (.node (.leaf 15162) (.leaf 13626)) (.node (.node (.node (.leaf 17152) (.node (.leaf 17024) (.node (.leaf 16768) (.leaf 16896)))) (.node (.leaf 17536) (.leaf 17664))) (.node (.leaf 17280) (.leaf 17408))))) (.node (.node (.node (.node (.node (.node (.leaf 14848) (.leaf 14976)) (.node (.leaf 15488) (.node (.node (.node (.leaf 15232) (.leaf 15872)) (.leaf 15360)) (.node (.leaf 15616) (.leaf 15744))))) (.node (.leaf 15104) (.leaf 16000))) (.node (.leaf 16128) (.leaf 5442))) (.node (.node (.leaf 16567) (.leaf 16311)) (.leaf 21376))) (.node (.node (.node (.leaf 19584) (.leaf 19840)) (.leaf 19712)) (.node (.node (.leaf 10913) (.leaf 11041)) (.leaf 1457))))) (.node (.node (.node (.node (.leaf 18304) (.leaf 18560)) (.leaf 18432)) (.node (.node (.leaf 20352) (.leaf 20480)) (.node (.leaf 20608) (.leaf 20736)))) (.node (.node (.leaf 21632) (.leaf 21504)) (.leaf 21760)))) (.node (.node (.node (.node (.node (.leaf 4224) (.leaf 4096)) (.leaf 4352)) (.node (.node (.leaf 2229) (.leaf 4736)) (.leaf 4480))) (.node (.node (.leaf 4864) (.leaf 5248)) (.node (.leaf 4608) (.leaf 5376)))) (.node (.leaf 4992) (.leaf 5120))))) (.node (.leaf 5026) (.node (.node (.node (.leaf 5154) (.leaf 4258)) (.leaf 4130)) (.leaf 4386)))

theorem wits_ok :
    (candsFromSlice slice33 opts0Tree_lit).zipAll (checkExtraWitness 7 [0, 0, 0] entryTree14) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp01 : slice33.Mem (p0, p1)) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromSlice slice33 opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromSlice
    exact BTree.mem_flatMap hp01 (BTree.mem_flatMap hfilt rfl)
  exact witness_of_zipAll_tree entryTree14_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G14Chunk33
