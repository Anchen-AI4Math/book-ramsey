module

public import LeapsInBounds.Proofs.Deg10ExtraCover.G15Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk9

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10ExtraCover.G15
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def wits : BTree ℕ :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 1564) (.leaf 2972)) (.leaf 2460)) (.node (.node (.node (.leaf 1948) (.leaf 2844)) (.node (.leaf 3100) (.leaf 2716))) (.node (.leaf 2076) (.leaf 1692)))) (.node (.node (.node (.node (.leaf 2204) (.leaf 3356)) (.node (.leaf 3484) (.leaf 3228))) (.node (.leaf 2332) (.leaf 1820))) (.leaf 2588))) (.node (.node (.node (.node (.node (.leaf 12570) (.leaf 12058)) (.node (.leaf 12442) (.leaf 11930))) (.leaf 13210)) (.node (.node (.node (.leaf 12954) (.node (.leaf 12314) (.leaf 11802))) (.leaf 13466)) (.leaf 13082))) (.node (.node (.node (.leaf 12698) (.node (.leaf 12186) (.leaf 11674))) (.leaf 13338)) (.leaf 12826)))) (.node (.node (.node (.node (.node (.leaf 2074) (.leaf 1690)) (.node (.node (.leaf 2586) (.leaf 1946)) (.leaf 3098))) (.node (.node (.node (.leaf 2330) (.node (.leaf 1818) (.leaf 1562))) (.leaf 2458)) (.node (.leaf 2202) (.leaf 3482)))) (.node (.node (.leaf 2970) (.node (.leaf 2842) (.leaf 2714))) (.node (.leaf 3354) (.leaf 3226)))) (.node (.node (.node (.node (.leaf 24588) (.leaf 24460)) (.node (.leaf 24708) (.node (.leaf 24836) (.leaf 24196)))) (.node (.node (.node (.leaf 24204) (.node (.leaf 24716) (.leaf 24452))) (.leaf 24332)) (.leaf 24844))) (.node (.leaf 24580) (.leaf 24324))))) (.node (.node (.node (.node (.node (.leaf 24454) (.leaf 24582)) (.node (.leaf 24327) (.leaf 24583))) (.node (.node (.leaf 24710) (.node (.leaf 24198) (.leaf 24326))) (.leaf 24455))) (.node (.node (.leaf 24839) (.node (.leaf 24199) (.leaf 24711))) (.leaf 24838))) (.node (.node (.node (.node (.leaf 24330) (.node (.leaf 24834) (.node (.node (.leaf 24202) (.leaf 24714)) (.leaf 24842)))) (.leaf 24586)) (.node (.node (.node (.node (.leaf 24322) (.leaf 24458)) (.node (.leaf 24706) (.leaf 24194))) (.leaf 24450)) (.leaf 24578))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 23554) (.node (.leaf 23810) (.leaf 24077))) (.node (.node (.leaf 23682) (.leaf 24066)) (.node (.leaf 23938) (.leaf 23821)))) (.node (.leaf 23693) (.leaf 23565))) (.node (.node (.node (.leaf 23298) (.node (.leaf 23426) (.leaf 23437))) (.leaf 23170)) (.node (.leaf 23309) (.leaf 23181)))) (.node (.node (.node (.node (.leaf 23688) (.leaf 23432)) (.node (.leaf 23560) (.node (.node (.leaf 23684) (.node (.leaf 24068) (.leaf 23172))) (.leaf 23556)))) (.node (.node (.node (.leaf 23940) (.leaf 23304)) (.node (.leaf 23812) (.node (.leaf 23176) (.leaf 24072)))) (.leaf 23816))) (.node (.leaf 23300) (.leaf 23428)))) (.node (.node (.node (.leaf 23306) (.node (.leaf 23814) (.node (.node (.leaf 23562) (.leaf 23178)) (.node (.leaf 24074) (.leaf 23690))))) (.node (.node (.node (.leaf 23174) (.leaf 23302)) (.node (.leaf 23430) (.leaf 23434))) (.leaf 23558))) (.node (.node (.leaf 23818) (.leaf 23942)) (.node (.leaf 23686) (.leaf 24070))))) (.node (.node (.node (.leaf 23297) (.node (.leaf 23809) (.leaf 23937))) (.node (.node (.node (.leaf 23180) (.leaf 23425)) (.node (.leaf 23436) (.leaf 23308))) (.node (.leaf 24076) (.leaf 23692)))) (.node (.node (.node (.leaf 23553) (.leaf 23681)) (.node (.node (.leaf 24065) (.leaf 23820)) (.leaf 23169))) (.leaf 23564)))) (.node (.node (.node (.node (.leaf 23427) (.leaf 23683)) (.node (.leaf 23431) (.leaf 23303))) (.node (.node (.leaf 24067) (.node (.leaf 23939) (.leaf 23815))) (.node (.leaf 23171) (.leaf 23299)))) (.node (.node (.node (.node (.leaf 24071) (.node (.leaf 23687) (.leaf 23559))) (.leaf 23175)) (.leaf 23555)) (.leaf 23811)))) (.node (.node (.node (.node (.node (.leaf 24069) (.leaf 23817)) (.leaf 23561)) (.node (.node (.node (.leaf 23433) (.leaf 23173)) (.node (.leaf 23305) (.leaf 23177))) (.node (.leaf 23301) (.leaf 23429)))) (.node (.leaf 23557) (.leaf 23685))) (.node (.node (.node (.leaf 23813) (.leaf 24073)) (.leaf 23941)) (.leaf 23689)))) (.node (.node (.node (.node (.node (.node (.leaf 23168) (.leaf 23552)) (.node (.leaf 23808) (.node (.leaf 23179) (.leaf 24075)))) (.node (.node (.leaf 23680) (.leaf 24064)) (.node (.leaf 23936) (.leaf 23819)))) (.node (.leaf 23691) (.leaf 23563))) (.node (.leaf 23296) (.leaf 23424))) (.node (.leaf 23435) (.leaf 23307))))))) (.node (.node (.node (.node (.node (.node (.leaf 1050) (.leaf 282)) (.node (.leaf 922) (.leaf 154))) (.node (.leaf 794) (.leaf 1434))) (.node (.node (.leaf 1178) (.node (.leaf 666) (.leaf 26))) (.leaf 1306))) (.node (.leaf 410) (.leaf 538))) (.node (.node (.node (.node (.node (.node (.leaf 3220) (.leaf 3348)) (.node (.leaf 2708) (.leaf 2836))) (.node (.node (.leaf 3476) (.leaf 2196)) (.node (.node (.leaf 3092) (.leaf 1940)) (.leaf 2580)))) (.leaf 2964)) (.node (.node (.node (.leaf 2452) (.leaf 1556)) (.node (.leaf 1812) (.leaf 2324))) (.node (.leaf 1684) (.leaf 2068)))) (.node (.node (.node (.node (.leaf 5140) (.leaf 4884)) (.node (.node (.leaf 4628) (.leaf 4756)) (.node (.node (.leaf 5012) (.leaf 3988)) (.leaf 4372)))) (.node (.node (.node (.leaf 3732) (.leaf 4244)) (.node (.leaf 3860) (.leaf 4500))) (.node (.leaf 3604) (.leaf 4116)))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 8724) (.node (.leaf 7828) (.node (.node (.leaf 8468) (.leaf 7572)) (.node (.leaf 8212) (.leaf 8340))))) (.node (.node (.node (.leaf 8852) (.leaf 8980)) (.leaf 9108)) (.leaf 8596))) (.node (.node (.leaf 8084) (.leaf 7956)) (.leaf 7700))) (.node (.node (.node (.leaf 7450) (.node (.leaf 7322) (.leaf 7194))) (.node (.leaf 6682) (.leaf 6554))) (.node (.node (.node (.leaf 6810) (.node (.leaf 6298) (.leaf 6170))) (.leaf 7066)) (.node (.leaf 6426) (.leaf 6938))))) (.node (.node (.node (.leaf 7706) (.node (.node (.leaf 8346) (.node (.leaf 8218) (.leaf 7578))) (.leaf 8474))) (.node (.node (.node (.node (.leaf 7962) (.leaf 8986)) (.node (.leaf 8090) (.leaf 8858))) (.leaf 8730)) (.leaf 7834))) (.node (.leaf 8602) (.leaf 9114)))) (.node (.node (.node (.leaf 6932) (.node (.leaf 7188) (.leaf 7316))) (.node (.node (.node (.leaf 7060) (.leaf 6164)) (.node (.leaf 6292) (.leaf 6804))) (.leaf 7444))) (.node (.node (.leaf 6548) (.leaf 6676)) (.leaf 6420)))) (.node (.node (.node (.leaf 18714) (.leaf 19354)) (.node (.node (.node (.leaf 19098) (.leaf 18586)) (.leaf 19738)) (.node (.leaf 19610) (.leaf 19226)))) (.node (.node (.node (.node (.leaf 18842) (.node (.leaf 18458) (.leaf 18330))) (.leaf 18970)) (.leaf 19482)) (.leaf 19866)))) (.node (.node (.node (.node (.leaf 22426) (.leaf 22810)) (.node (.node (.node (.leaf 23066) (.node (.leaf 22682) (.leaf 22298))) (.leaf 22292)) (.node (.leaf 22676) (.leaf 23060)))) (.node (.leaf 22804) (.leaf 22938))) (.node (.node (.leaf 22548) (.leaf 22420)) (.leaf 22932)))) (.node (.node (.node (.node (.node (.node (.leaf 18964) (.leaf 18324)) (.node (.node (.leaf 19604) (.leaf 19732)) (.leaf 18580))) (.node (.node (.leaf 18452) (.leaf 18836)) (.node (.leaf 19092) (.leaf 19860)))) (.node (.leaf 18708) (.leaf 19476))) (.leaf 19348)) (.leaf 19220))))))

theorem wits_ok :
    (candsFromU u9 trie1_lit opts0Tree_lit).zipAll (checkExtraWitness 7 [1, 1, 0] entryTree15) wits = true := by
  decide

theorem exclude_mem {p0 p1 p2 : ℕ}
    (hp0 : u9.Mem p0) (hp1 : opts1Tree_lit.Mem p1) (hp2 : opts0Tree_lit.Mem p2)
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
  have hm : (candsFromU u9 trie1_lit opts0Tree_lit).Mem [p0, p1, p2] := by
    unfold candsFromU
    exact BTree.mem_flatMap hp0 (BTree.mem_flatMap hfilt1 (BTree.mem_flatMap hfilt2 rfl))
  exact witness_of_zipAll_tree entryTree15_mem wits_ok hm

end LeapsInBounds.Proofs.Deg10ExtraCover.G15Chunk9
