module

public import LeapsInBounds.Proofs.Deg10ExtraCover.Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10ExtraCover.G18

open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10Certs
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

def opts0Tree_lit : BTree ℕ :=
  .node (.node (.node (.node (.node (.leaf 10847) (.node (.leaf 11823) (.node (.node (.leaf 11087) (.leaf 13135)) (.leaf 11599)))) (.leaf 11863)) (.node (.node (.leaf 6779) (.node (.node (.node (.node (.leaf 7019) (.leaf 11115)) (.leaf 13163)) (.node (.leaf 7531) (.leaf 11627))) (.node (.leaf 13227) (.leaf 11691)))) (.node (.node (.leaf 7795) (.leaf 11891)) (.node (.leaf 13283) (.node (.leaf 11747) (.leaf 13795)))))) (.node (.node (.node (.node (.node (.leaf 5821) (.node (.leaf 7741) (.leaf 11837))) (.node (.leaf 5597) (.node (.node (.leaf 13149) (.node (.leaf 7517) (.leaf 11613))) (.node (.leaf 7773) (.leaf 11869))))) (.node (.node (.node (.leaf 13229) (.node (.leaf 11693) (.leaf 13741))) (.node (.leaf 11949) (.leaf 13997))) (.node (.leaf 13261) (.node (.leaf 11725) (.leaf 13773))))) (.node (.leaf 14005) (.node (.leaf 13781) (.leaf 14037)))) (.node (.node (.leaf 7545) (.leaf 7801)) (.leaf 7657)))) (.node (.node (.node (.node (.node (.leaf 7006) (.leaf 11102)) (.node (.node (.leaf 11182) (.leaf 13230)) (.leaf 11694))) (.node (.leaf 11958) (.node (.leaf 13270) (.leaf 11734)))) (.node (.leaf 7034) (.leaf 7666))) (.node (.node (.leaf 7612) (.leaf 7868)) (.leaf 7644)))

theorem opts0_beq :
    (bbTree 9 6 5 (mkBbSteps (colsList 9)) 0 0 (List.replicate 9 0)).beq opts0Tree_lit = true := by
  decide

theorem opts0_eq :
    bbTree 9 6 5 (mkBbSteps (colsList 9)) 0 0 (List.replicate 9 0) = opts0Tree_lit :=
  BTree.eq_of_beq opts0_beq

def entryTree18 : EntryTree :=
  .node 6 (.node 3 (.node 1 (.leaf [585, 83, 613, 658, 665, 165, 678, 714, 809, 298, 818, 332, 852, 404]) (.node 1 (.leaf [585, 83, 613, 658, 665, 677, 166, 714, 297, 810, 818, 332, 852, 404]) (.leaf [73, 595, 613, 658, 665, 165, 678, 202, 809, 810, 306, 844, 852, 404]))) (.node 1 (.leaf [585, 595, 101, 658, 153, 677, 678, 202, 809, 810, 306, 844, 852, 404]) (.node 1 (.leaf [73, 595, 101, 658, 665, 677, 678, 202, 809, 810, 306, 844, 852, 404]) (.leaf [585, 83, 613, 658, 665, 165, 678, 202, 809, 298, 818, 844, 852, 404])))) (.node 3 (.node 1 (.leaf [585, 595, 101, 658, 153, 677, 678, 202, 809, 298, 818, 844, 852, 404]) (.node 1 (.leaf [73, 83, 613, 658, 665, 165, 678, 714, 809, 298, 818, 844, 852, 404]) (.leaf [585, 83, 101, 658, 153, 677, 678, 714, 809, 298, 818, 844, 852, 404]))) (.node 2 (.node 1 (.leaf [73, 595, 101, 146, 665, 677, 678, 714, 809, 298, 818, 844, 852, 404]) (.leaf [585, 83, 613, 658, 665, 165, 678, 202, 297, 810, 818, 844, 852, 404])) (.node 1 (.leaf [585, 595, 613, 658, 153, 165, 678, 202, 809, 298, 818, 844, 340, 916]) (.leaf [73, 595, 613, 146, 665, 165, 678, 714, 809, 298, 818, 844, 340, 916]))))

theorem entryTree18_mem : ∀ M ∈ entryTree18.toList, (18, M) ∈ allEntries :=
  mem_allEntries_of_entryTree_allOK (by decide)

def cands18 : BTree (List ℕ) :=
  (opts0Tree_lit.filter fun p => maxColDegOK 9 [p]).flatMap fun p => .leaf [p]

def wits18 : BTree ℕ :=
  .node (.node (.node (.node (.node (.leaf 2) (.node (.leaf 1025) (.node (.node (.leaf 642) (.leaf 771)) (.leaf 1408)))) (.leaf 901)) (.node (.node (.leaf 130) (.node (.node (.node (.node (.leaf 384) (.leaf 1282)) (.leaf 387)) (.node (.leaf 768) (.leaf 644))) (.node (.leaf 129) (.leaf 1)))) (.node (.node (.leaf 516) (.leaf 260)) (.node (.leaf 515) (.node (.leaf 900) (.leaf 259)))))) (.node (.node (.node (.node (.node (.leaf 128) (.node (.leaf 385) (.leaf 769))) (.node (.leaf 0) (.node (.node (.leaf 1026) (.node (.leaf 640) (.leaf 1409))) (.node (.leaf 1280) (.leaf 645))))) (.node (.node (.node (.leaf 386) (.node (.leaf 641) (.leaf 1281))) (.node (.leaf 773) (.leaf 389))) (.node (.leaf 770) (.node (.leaf 1410) (.leaf 643))))) (.node (.leaf 517) (.node (.leaf 899) (.leaf 261)))) (.node (.node (.leaf 772) (.leaf 388)) (.leaf 1024)))) (.node (.node (.node (.node (.node (.leaf 256) (.leaf 898)) (.node (.node (.leaf 258) (.leaf 514)) (.leaf 897))) (.node (.leaf 1153) (.node (.leaf 1154) (.leaf 1536)))) (.node (.leaf 512) (.leaf 1152))) (.node (.node (.leaf 257) (.leaf 513)) (.leaf 896)))

theorem wits18_ok :
    cands18.zipAll (checkExtraWitness 9 [0] entryTree18) wits18 = true := by
  decide

theorem cover {p0 : ℕ}
    (hm0 : p0 < 2 ^ 14) (hhi0 : bitCount14 p0 ≤ 9) (hlo0 : 6 ≤ bitCount14 p0)
    (hdiff0 : ∀ c ∈ colsList 9, 5 ≤ bitCount14 p0 - interCount14 p0 c)
    (hdeg : maxColDegOK 9 [p0] = true) :
    ∃ aut ∈ autList 9, ∃ ep ∈ epList [0], ∃ M,
      (18, M) ∈ allEntries ∧
      M = combinedMasks 9 aut.2.2 (ep.map fun j => [p0].getD j 0) := by
  have hp0 : opts0Tree_lit.Mem p0 := by
    rw [← opts0_eq]
    exact mem_bbTree_of_valid' 9 6 5 (colsList 9) rfl p0 hm0 hhi0 hlo0 hdiff0
  have hmem : cands18.Mem [p0] :=
    BTree.mem_flatMap (BTree.mem_filter hp0 hdeg) rfl
  exact witness_of_zipAll_tree entryTree18_mem wits18_ok hmem

#print axioms cover

end LeapsInBounds.Proofs.Deg10ExtraCover.G18
