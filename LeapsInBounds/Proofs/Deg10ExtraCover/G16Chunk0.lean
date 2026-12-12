module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G16Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G16Chunk0

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G16
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def cands : BTree (List ℕ) :=
  slice0.flatMap fun pq => .leaf [pq.1, pq.2]

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2944) (.leaf 2957)) (.leaf 3584)) (.node (.node (.leaf 3337) (.leaf 3465)) (.node (.node (.leaf 3072) (.leaf 3081)) (.leaf 2948)))) (.node (.node (.node (.leaf 3456) (.leaf 3328)) (.node (.node (.leaf 2953) (.leaf 3076)) (.leaf 3085))) (.leaf 3200))) (.node (.node (.leaf 1420) (.leaf 524)) (.leaf 908))) (.node (.node (.leaf 1413) (.leaf 901)) (.leaf 517))) (.node (.leaf 2574) (.node (.leaf 526) (.leaf 910)))) (.node (.node (.node (.node (.leaf 11013) (.node (.node (.leaf 5532) (.leaf 11141)) (.leaf 12549))) (.node (.leaf 11269) (.leaf 12677))) (.node (.node (.leaf 11397) (.leaf 11406)) (.leaf 11278))) (.node (.leaf 2567) (.node (.leaf 903) (.leaf 519))))) (.node (.node (.node (.node (.leaf 5400) (.leaf 9482)) (.node (.leaf 8842) (.leaf 10506))) (.node (.leaf 8846) (.leaf 9610))) (.node (.node (.node (.leaf 1416) (.leaf 520)) (.leaf 904)) (.leaf 6531)))) (.node (.node (.node (.node (.leaf 4497) (.leaf 8202)) (.node (.leaf 6926) (.leaf 6538))) (.node (.node (.node (.node (.node (.leaf 15132) (.leaf 14101)) (.leaf 14993)) (.node (.node (.leaf 15772) (.leaf 16149)) (.leaf 16026))) (.node (.leaf 6940) (.node (.node (.leaf 15891) (.leaf 16408)) (.leaf 17182)))) (.node (.node (.node (.node (.leaf 1409) (.leaf 897)) (.leaf 513)) (.node (.node (.node (.leaf 9475) (.leaf 5393)) (.node (.leaf 8839) (.leaf 9603))) (.node (.leaf 8835) (.leaf 10499)))) (.node (.node (.node (.node (.node (.leaf 11144) (.leaf 11016)) (.leaf 5521)) (.leaf 12552)) (.node (.node (.leaf 11271) (.leaf 11399)) (.leaf 11400))) (.node (.leaf 11272) (.leaf 12679)))))) (.node (.leaf 16263) (.node (.node (.node (.node (.leaf 15004) (.leaf 14104)) (.leaf 15121)) (.node (.node (.node (.leaf 6929) (.leaf 16405)) (.leaf 15898)) (.leaf 17175))) (.node (.node (.leaf 16019) (.leaf 16152)) (.leaf 15761)))))

theorem wits_ok :
    cands.zipAll (checkExtraWitness 8 [0, 0] entryTree16) wits = true := by
  decide

theorem exclude_mem {p0 p1 : ℕ} (hmem : slice0.Mem (p0, p1)) :
    ∃ aut ∈ autList 8, ∃ ep ∈ epList [0, 0], ∃ M,
      (16, M) ∈ allEntries ∧
      M = combinedMasks 8 aut.2.2 (ep.map fun j => [p0, p1].getD j 0) := by
  have hm : cands.Mem [p0, p1] := by
    unfold cands
    exact BTree.mem_flatMap hmem rfl
  exact witness_of_zipAll_tree entryTree16_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G16Chunk0
