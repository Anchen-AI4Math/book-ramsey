module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G16Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G16Chunk4

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G16
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def cands : BTree (List ℕ) :=
  slice4.flatMap fun pq => .leaf [pq.1, pq.2]

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 796) (.leaf 670)) (.node (.leaf 6656) (.leaf 2199))) (.node (.leaf 6784) (.node (.leaf 792) (.leaf 7552)))) (.node (.leaf 7424) (.leaf 7680))) (.node (.leaf 7936) (.leaf 5147))) (.node (.node (.node (.leaf 6144) (.node (.leaf 666) (.node (.node (.leaf 4505) (.leaf 7296)) (.leaf 7569)))) (.node (.node (.node (.leaf 6276) (.leaf 7808)) (.leaf 8320)) (.leaf 6912))) (.node (.leaf 7428) (.leaf 8192)))) (.node (.node (.node (.node (.node (.leaf 6272) (.leaf 2195)) (.node (.node (.leaf 6400) (.leaf 7040)) (.leaf 7168))) (.node (.node (.node (.leaf 7684) (.leaf 7812)) (.node (.leaf 6660) (.leaf 6916))) (.leaf 8064))) (.leaf 8324)) (.leaf 6528))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1308) (.leaf 1941)) (.leaf 1054)) (.node (.leaf 11934) (.leaf 2455))) (.node (.leaf 9758) (.node (.leaf 2328) (.leaf 8339)))) (.node (.leaf 7454) (.node (.leaf 1169) (.leaf 10643)))) (.node (.leaf 3090) (.node (.leaf 14485) (.leaf 11410)))) (.node (.node (.node (.node (.leaf 1818) (.leaf 12188)) (.node (.leaf 10012) (.leaf 7697))) (.node (.node (.node (.leaf 14362) (.leaf 16512)) (.leaf 16768)) (.node (.leaf 15744) (.leaf 15872)))) (.node (.leaf 16896) (.leaf 16000)))) (.node (.node (.node (.leaf 1555) (.node (.node (.leaf 15507) (.leaf 7836)) (.leaf 9873))) (.node (.node (.node (.leaf 16787) (.leaf 17024)) (.node (.node (.leaf 12049) (.leaf 16128)) (.leaf 16384))) (.leaf 16640))) (.leaf 16256)))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 11797) (.leaf 8986)) (.node (.leaf 13057) (.leaf 12941))) (.node (.leaf 9106) (.leaf 11538))) (.node (.node (.node (.leaf 11548) (.leaf 9116)) (.node (.leaf 13185) (.leaf 13313))) (.node (.leaf 13441) (.leaf 13569)))) (.node (.node (.node (.leaf 8465) (.node (.node (.node (.leaf 10897) (.leaf 13325)) (.leaf 13197)) (.leaf 12801))) (.node (.leaf 12929) (.leaf 13697))) (.leaf 12813))) (.leaf 14209)) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 412) (.leaf 2078)) (.node (.leaf 12309) (.leaf 23))) (.node (.leaf 10778) (.node (.leaf 408) (.leaf 6163)))) (.node (.leaf 14989) (.leaf 14861))) (.node (.leaf 9362) (.leaf 5019))) (.node (.node (.node (.leaf 2074) (.node (.leaf 9240) (.leaf 7953))) (.node (.leaf 15497) (.node (.leaf 15241) (.leaf 15113)))) (.node (.leaf 14985) (.leaf 15369)))) (.node (.node (.node (.node (.leaf 19) (.node (.leaf 6424) (.leaf 10129))) (.node (.node (.leaf 15501) (.node (.node (.leaf 12305) (.leaf 14857)) (.leaf 15245))) (.leaf 15625))) (.leaf 15117)) (.leaf 14729))) (.node (.node (.node (.leaf 4488) (.leaf 4866)) (.node (.node (.leaf 5128) (.leaf 4364)) (.leaf 6018))) (.node (.node (.leaf 4360) (.leaf 5250)) (.leaf 5896))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 284) (.leaf 1685)) (.node (.leaf 12446) (.leaf 151))) (.node (.leaf 10270) (.node (.leaf 152) (.leaf 6295)))) (.leaf 13837)) (.node (.node (.leaf 8594) (.leaf 4763)) (.leaf 11026))) (.node (.node (.node (.leaf 1690) (.leaf 11667)) (.node (.node (.leaf 14338) (.leaf 14466)) (.node (.leaf 13954) (.leaf 14082)))) (.node (.leaf 14477) (.node (.leaf 14093) (.leaf 14221))))) (.node (.node (.node (.leaf 275) (.node (.leaf 6296) (.leaf 10257))) (.node (.node (.leaf 14349) (.node (.node (.leaf 12433) (.leaf 13965)) (.leaf 13826))) (.leaf 14594))) (.leaf 14210))))) (.node (.node (.node (.node (.node (.node (.leaf 653) (.node (.leaf 1165) (.leaf 1037))) (.node (.leaf 2061) (.leaf 1677))) (.node (.node (.node (.node (.leaf 397) (.leaf 781)) (.node (.node (.leaf 141) (.leaf 2445)) (.leaf 2317))) (.node (.leaf 1933) (.leaf 909))) (.leaf 1421))) (.node (.node (.node (.node (.leaf 269) (.node (.leaf 13) (.leaf 2189))) (.node (.node (.leaf 1805) (.leaf 1549)) (.leaf 2573))) (.leaf 1293)) (.leaf 525))) (.node (.node (.leaf 11654) (.node (.node (.node (.leaf 6673) (.node (.leaf 11910) (.leaf 12038))) (.leaf 12166)) (.leaf 12550))) (.node (.node (.leaf 6684) (.node (.node (.leaf 12175) (.leaf 12047)) (.leaf 12559))) (.leaf 11919)))) (.node (.node (.node (.node (.leaf 7315) (.node (.leaf 10635) (.leaf 9995))) (.leaf 9227)) (.node (.node (.leaf 6801) (.node (.leaf 9867) (.leaf 9739))) (.node (.leaf 10639) (.leaf 9611)))) (.node (.node (.node (.leaf 9999) (.leaf 9871)) (.leaf 10379)) (.leaf 9743))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1180) (.leaf 2325)) (.leaf 2462)) (.leaf 1047)) (.node (.leaf 10650) (.node (.leaf 1944) (.leaf 7447)))) (.node (.leaf 8346) (.node (.node (.leaf 1297) (.leaf 9751)) (.leaf 11927)))) (.node (.leaf 3099) (.node (.leaf 14488) (.leaf 11419)))) (.node (.node (.node (.node (.leaf 15514) (.node (.node (.leaf 1562) (.leaf 12060)) (.node (.node (.leaf 4381) (.leaf 9884)) (.leaf 7825)))) (.node (.leaf 17045) (.leaf 16397))) (.node (.leaf 16794) (.node (.leaf 16141) (.leaf 16269)))) (.leaf 16653))) (.node (.node (.node (.node (.leaf 14355) (.leaf 1811)) (.node (.leaf 7708) (.leaf 10001))) (.node (.node (.leaf 16915) (.leaf 16781)) (.node (.node (.leaf 12177) (.leaf 16013)) (.leaf 15885)))) (.node (.leaf 16529) (.leaf 15757))))) (.node (.node (.leaf 8081) (.leaf 16661)) (.node (.leaf 16664) (.leaf 16657)))

theorem wits_ok :
    cands.zipAll (checkExtraWitness 8 [0, 0] entryTree16) wits = true := by
  decide

theorem exclude_mem {p0 p1 : ℕ} (hmem : slice4.Mem (p0, p1)) :
    ∃ aut ∈ autList 8, ∃ ep ∈ epList [0, 0], ∃ M,
      (16, M) ∈ allEntries ∧
      M = combinedMasks 8 aut.2.2 (ep.map fun j => [p0, p1].getD j 0) := by
  have hm : cands.Mem [p0, p1] := by
    unfold cands
    exact BTree.mem_flatMap hmem rfl
  exact witness_of_zipAll_tree entryTree16_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G16Chunk4
