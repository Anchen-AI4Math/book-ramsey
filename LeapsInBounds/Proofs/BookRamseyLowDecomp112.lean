module

public import LeapsInBounds.Proofs.BookRamseyLowCanon112
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyOneLow112

open scoped BigOperators
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyPaperCounts
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyProfileTransport
open LeapsInBounds.Proofs.BookRamseyProfileCoverage
open LeapsInBounds.Proofs.WeightedEdgeCover
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycles
def validDecomp112 (d ms : List ℕ) : Bool :=
  (ms.length == 16) &&
  ((List.range 15).all fun z => decide (ms.getD z 0 ≤ ms.getD (z + 1) 0)) &&
  (ms.all fun m => decide (m < 256) && (bitCount 8 m == 3)) &&
  ((List.finRange 28).all fun k =>
    let p := pairs8.getD k.val (0, 0)
    (ms.countP fun m => m.testBit p.1 && m.testBit p.2) + d.getD k.val 0 == cap8.getD k.val 0)

theorem sorted_decomp_112 {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hroot : RootPartition A r S T)
    (hTcard : T.card = 16) (hu_deg : ∀ u, u ≠ r → deg A u = 9)
    (hT_Sdeg : ∀ t ∈ T, (∑ s ∈ S, A t s) = 3)
    {ψ₁ : Fin 8 ≃ {u // u ∈ S}} (hC₁ : C8Labeling A S ψ₁) :
    ∃ β : Fin 16 ≃ {z // z ∈ T}, validDecomp112 (dList A T ψ₁)
      ((List.finRange 16).map fun z => mask8 A ψ₁ (β z).1) = true := by
    classical
    have hT_fintype : Fintype.card {z // z ∈ T} = 16 := by simp [hTcard]
    let β₀ : Fin 16 ≃ {z // z ∈ T} := (Fintype.equivFinOfCardEq hT_fintype).symm
    let σ₁ := Tuple.sort (fun z : Fin 16 => mask8 A ψ₁ (β₀ z).1)
    let β₁ : Fin 16 ≃ {z // z ∈ T} := σ₁.trans β₀
    let ms₁ : List ℕ := (List.finRange 16).map fun z => mask8 A ψ₁ (β₁ z).1
    have hms1_mono : Monotone (fun z : Fin 16 => mask8 A ψ₁ (β₁ z).1) :=
      Tuple.monotone_sort (fun z : Fin 16 => mask8 A ψ₁ (β₀ z).1)
    have hbinS : ∀ t : Fin 25, ∀ s ∈ S, A t s = 0 ∨ A t s = 1 := fun t s _ => h.binary t s
    have hms1_decomp : validDecomp112 (dList A T ψ₁) ms₁ = true := by
      unfold validDecomp112
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨by simp [ms₁], ?_⟩, ?_⟩, ?_⟩
      · rw [List.all_eq_true]
        intro z hz
        have hz15 : z < 15 := List.mem_range.mp hz
        simp only [ms₁, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp; omega : z < (List.finRange 16).length),
          List.getElem?_eq_getElem (by simp; omega : z + 1 < (List.finRange 16).length),
          List.getElem_finRange, Option.map_some, Option.getD_some]
        apply decide_eq_true; exact hms1_mono (by simp [Fin.le_def])
      · rw [List.all_eq_true]
        intro m hm
        rcases List.mem_map.mp hm with ⟨z, _, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨mask8_lt A ψ₁ _, bitCount_mask8 A ψ₁ _ (hT_Sdeg _ (β₁ z).2) (hbinS _)⟩
      · rw [List.all_eq_true]
        intro k _
        let p := pairs8.getD k.val (0, 0)
        have hp := pairs8_getD_pair k
        have hcnt_eq : (ms₁.countP fun m => m.testBit p.1 && m.testBit p.2) =
            pairMult8 A T ψ₁ ⟨p.1, Nat.lt_trans hp.1 hp.2⟩ ⟨p.2, hp.2⟩ := by
          rw [pairMult8_eq_sum_mask8]
          have hsum_t : (∑ t ∈ T, if (mask8 A ψ₁ t).testBit p.1 && (mask8 A ψ₁ t).testBit p.2 then 1 else 0) =
              ∑ z : Fin 16, if (mask8 A ψ₁ (β₁ z).1).testBit p.1 && (mask8 A ψ₁ (β₁ z).1).testBit p.2 then 1 else 0 := by
            symm
            exact Finset.sum_bij (fun z _ => (β₁ z).1) (fun z _ => (β₁ z).2)
              (fun z₁ _ z₂ _ he => β₁.injective (Subtype.ext he))
              (fun t ht => ⟨β₁.symm ⟨t, ht⟩, Finset.mem_univ _, by simp⟩)
              (fun _ _ => rfl)
          unfold ms₁; rw [hsum_t, List.countP_map, List.countP_eq_length_filter]
          have hmap1 : ((List.finRange 16).filter fun z : Fin 16 =>
              (mask8 A ψ₁ (β₁ z).1).testBit p.1 && (mask8 A ψ₁ (β₁ z).1).testBit p.2).length =
              ∑ z : Fin 16, if (mask8 A ψ₁ (β₁ z).1).testBit p.1 && (mask8 A ψ₁ (β₁ z).1).testBit p.2 then 1 else 0 := by
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 16).filter _), ← Finset.card_filter]
            congr 1; ext z; simp
          simpa [Function.comp_def] using hmap1
        have hbound : pairMult8 A T ψ₁ ⟨p.1, Nat.lt_trans hp.1 hp.2⟩ ⟨p.2, hp.2⟩ ≤ cap8.getD k.val 0 := by
          rw [cap8_getD_eq k]; exact pairMult8_le_cap h hroot hu_deg hC₁ hp.1
        have hd_get : (dList A T ψ₁).getD k.val 0 =
            cap8.getD k.val 0 - pairMult8 A T ψ₁ ⟨p.1, Nat.lt_trans hp.1 hp.2⟩ ⟨p.2, hp.2⟩ := by
          simp [dList, List.getD_eq_getElem?_getD, p]
        apply beq_iff_eq.mpr; rw [hcnt_eq, hd_get]
        omega
    exact ⟨β₁, hms1_decomp⟩
#print axioms sorted_decomp_112
def permMasks16 (s : Bool) (rot : ℕ) (ms : List ℕ) : List ℕ :=
  (ms.map (permMask8 s rot)).mergeSort (· ≤ ·)

def canonMask16 (ms : List ℕ) : List ℕ :=
  auts8.foldl (fun best sr =>
    let cand := permMasks16 sr.1 sr.2.val ms
    if lexLeNatList cand best then cand else best) (permMasks16 true 0 ms)

theorem canonMask16_mem (ms : List ℕ) :
    ∃ sr ∈ auts8, canonMask16 ms = permMasks16 sr.1 sr.2.val ms := by
  let P := fun l => ∃ sr ∈ auts8, l = permMasks16 sr.1 sr.2.val ms
  suffices hf : ∀ l : List (Bool × Fin 8), (∀ a ∈ l, a ∈ auts8) → ∀ b, P b →
      P (l.foldl (fun best sr =>
        let cand := permMasks16 sr.1 sr.2.val ms
        if lexLeNatList cand best then cand else best) b) from
    hf auts8 (fun _ h => h) _ ⟨(true, 0), by decide, rfl⟩
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons a l ih =>
    intro hl b hb
    rw [List.foldl_cons]
    apply ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    dsimp only
    split
    · exact ⟨a, hl a (by simp), rfl⟩
    · exact hb

theorem canonical_attachment_112 {A : Fin 25 → Fin 25 → ℤ}
    {S T : Finset (Fin 25)} {ψ₁ : Fin 8 ≃ {u // u ∈ S}}
    (hC₁ : C8Labeling A S ψ₁) (β₁ : Fin 16 ≃ {z // z ∈ T}) :
    ∃ (ψ : Fin 8 ≃ {u // u ∈ S}) (β : Fin 16 ≃ {z // z ∈ T}),
      C8Labeling A S ψ ∧ ((List.finRange 16).map fun z => mask8 A ψ (β z).1) =
        canonMask16 ((List.finRange 16).map fun z => mask8 A ψ₁ (β₁ z).1) := by
    let ms₁ := (List.finRange 16).map fun z => mask8 A ψ₁ (β₁ z).1
    obtain ⟨sr2, _, hcanon_eq⟩ := canonMask16_mem ms₁
    let ψ₂ := (dihEquiv sr2.1 sr2.2).symm.trans ψ₁
    have hC₂ : C8Labeling A S ψ₂ := relabelInv_isC8 hC₁ sr2.1 sr2.2
    let σ₂ := Tuple.sort (fun z : Fin 16 => mask8 A ψ₂ (β₁ z).1)
    let β₂ : Fin 16 ≃ {z // z ∈ T} := σ₂.trans β₁
    let ms₂ : List ℕ := (List.finRange 16).map fun z => mask8 A ψ₂ (β₂ z).1
    have hms2_sorted : ms₂.Pairwise (· ≤ ·) := by
      have hmono := Tuple.monotone_sort (fun z : Fin 16 => mask8 A ψ₂ (β₁ z).1)
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [ms₂, List.getElem_map, List.getElem_finRange]
      exact hmono (by simp [Fin.le_def]; exact hij.le)
    have hms2_perm : ms₂.Perm (permMasks16 sr2.1 sr2.2.val ms₁) := by
      have hperm_sort : (ms₂).Perm ((List.finRange 16).map fun z => mask8 A ψ₂ (β₁ z).1) := by
        have hσ : (List.map σ₂ (List.finRange 16)).Perm (List.finRange 16) := by
          rw [List.perm_iff_count]
          intro x
          have hnod1 : (List.map σ₂ (List.finRange 16)).Nodup := (List.nodup_finRange 16).map σ₂.injective
          have hnod2 : (List.finRange 16).Nodup := List.nodup_finRange 16
          rw [List.count_eq_one_of_mem hnod1 (List.mem_map.mpr ⟨σ₂.symm x, List.mem_finRange _, by simp⟩),
            List.count_eq_one_of_mem hnod2 (List.mem_finRange x)]
        simpa [ms₂, β₂, Function.comp_def] using hσ.map (fun z => mask8 A ψ₂ (β₁ z).1)
      have hmap_eq : ((List.finRange 16).map fun z => mask8 A ψ₂ (β₁ z).1) =
          ms₁.map (permMask8 sr2.1 sr2.2.val) := by
        simp only [ms₁, List.map_map, Function.comp_def]
        congr 1; ext z; exact mask8_relabelInv ψ₁ sr2.1 sr2.2 (β₁ z).1
      have hmerge : (permMasks16 sr2.1 sr2.2.val ms₁).Perm (ms₁.map (permMask8 sr2.1 sr2.2.val)) :=
        List.mergeSort_perm _ _
      exact hperm_sort.trans (hmap_eq ▸ hmerge.symm)
    have hperm_sorted : (permMasks16 sr2.1 sr2.2.val ms₁).Pairwise (· ≤ ·) := by
      unfold permMasks16
      exact List.pairwise_mergeSort' (· ≤ ·) (ms₁.map (permMask8 sr2.1 sr2.2.val))
    have hms2_eq : ms₂ = canonMask16 ms₁ := by
      rw [hcanon_eq]
      exact hms2_perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2) hms2_sorted hperm_sorted
    exact ⟨ψ₂, β₂, hC₂, hms2_eq⟩
#print axioms canonical_attachment_112
end LeapsInBounds.Proofs.BookRamseyOneLow112
