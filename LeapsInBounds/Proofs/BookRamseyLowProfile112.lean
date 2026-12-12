module

public import LeapsInBounds.Proofs.BookRamseyLowRoot112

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
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycles
theorem sum_equiv_finset {n : ℕ} (S : Finset (Fin 25))
    (α : Fin n ≃ {u // u ∈ S}) (f : Fin 25 → ℤ) :
    (∑ i : Fin n, f (α i).1) = ∑ u ∈ S, f u :=
  Finset.sum_bij (fun i _ => (α i).1) (fun i _ => (α i).2)
    (fun i₁ _ i₂ _ he => α.injective (Subtype.ext he))
    (fun u hu => ⟨α.symm ⟨u, hu⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ => rfl)

noncomputable def equivOfLabeling8 {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    {cs : List Comp} {φ : Fin 25 → Fin 8} (hL : ProfileLabeling A S 8 cs φ) :
    Fin 8 ≃ {u // u ∈ S} where
  toFun y := ⟨Classical.choose (hL.surj y), (Classical.choose_spec (hL.surj y)).1⟩
  invFun u := φ u.1
  left_inv y := (Classical.choose_spec (hL.surj y)).2
  right_inv u := Subtype.ext (hL.inj _ (Classical.choose_spec (hL.surj (φ u.1))).1 u.1 u.2
    (Classical.choose_spec (hL.surj (φ u.1))).2)

theorem adj_equivOfLabeling8 {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    {cs : List Comp} {φ : Fin 25 → Fin 8} (hL : ProfileLabeling A S 8 cs φ)
    (a b : Fin 8) :
    A (equivOfLabeling8 hL a).1 (equivOfLabeling8 hL b).1 = canonAdj 8 cs a b := by
  have ha := (Classical.choose_spec (hL.surj a)).2
  have hb := (Classical.choose_spec (hL.surj b)).2
  rw [hL.adj _ (equivOfLabeling8 hL a).2 _ (equivOfLabeling8 hL b).2]
  simp only [equivOfLabeling8, Equiv.coe_fn_mk, ha, hb]

/-! ## 2-regular classification of `G[S]` via `profileCoverage` -/

private def isTwoRegular8 (cs : List Comp) : Bool :=
  (List.finRange 8).all fun a =>
    ((List.finRange 8).countP fun b => decide (canonAdj 8 cs a b = 1)) == 2

private theorem two_regular_profiles_8 :
    (profiles 8).filter isTwoRegular8 =
      [[Comp.cycle 3, Comp.cycle 5], [Comp.cycle 4, Comp.cycle 4], [Comp.cycle 8]] := by
  decide

theorem two_reg_profile_112 {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hroot : RootPartition A r S T)
    (hS : S.card = 8) (hdeg2 : ∀ s ∈ S, (∑ u ∈ S, A s u) = 2) :
    ∃ (cs : List Comp) (φ : Fin 25 → Fin 8),
      (cs = [Comp.cycle 3, Comp.cycle 5] ∨ cs = [Comp.cycle 4, Comp.cycle 4] ∨
        cs = [Comp.cycle 8]) ∧ ProfileLabeling A S 8 cs φ := by
  obtain ⟨cs, φ, hcs, hL⟩ := profileCoverage_of_red (by decide : 1 ≤ 8) h hroot.red_in_S hS
  let ψ := equivOfLabeling8 hL
  have h2 : isTwoRegular8 cs = true := by
    unfold isTwoRegular8
    rw [List.all_eq_true]
    intro a _
    rw [beq_iff_eq]
    have hsum := hdeg2 (ψ a).1 (ψ a).2
    rw [← sum_equiv_finset S ψ (fun u => A (ψ a).1 u)] at hsum
    have hcanon : (∑ b : Fin 8, A (ψ a).1 (ψ b).1) =
        ∑ b : Fin 8, canonAdj 8 cs a b :=
      Finset.sum_congr rfl (fun b _ => adj_equivOfLabeling8 hL a b)
    rw [hcanon] at hsum
    have hbin : ∀ b ∈ List.finRange 8, canonAdj 8 cs a b = 0 ∨ canonAdj 8 cs a b = 1 := by
      intro b _
      rw [← adj_equivOfLabeling8 hL a b]
      exact h.binary _ _
    have hcnt : (((List.finRange 8).countP (fun b => decide (canonAdj 8 cs a b = 1)) : ℕ) : ℤ) = 2 := by
      rw [List.countP_eq_length_filter]
      have hcard : ((List.finRange 8).filter (fun b => decide (canonAdj 8 cs a b = 1))).length =
          ((Finset.univ.filter (fun b : Fin 8 => canonAdj 8 cs a b = 1))).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _)]
        congr 1; ext b; simp
      rw [hcard, ← sum_filter_one_eq_card Finset.univ (fun b => canonAdj 8 cs a b)
        (fun b _ => hbin b (List.mem_finRange b))]
      exact hsum
    omega
  have hmem : cs ∈ (profiles 8).filter isTwoRegular8 :=
    List.mem_filter.mpr ⟨hcs, h2⟩
  rw [two_regular_profiles_8] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  exact ⟨cs, φ, hmem, hL⟩
#print axioms two_reg_profile_112

theorem exclude_C3_C5_112 {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hroot : RootPartition A r S T)
    (hT : T.card = 16) (hTdeg : ∀ s ∈ S, ((extNbrs A T s).card : ℤ) = 6)
    {φ : Fin 25 → Fin 8} (hL : ProfileLabeling A S 8 [Comp.cycle 3, Comp.cycle 5] φ) :
    False := by
  let ψ := equivOfLabeling8 hL
  have hK3 : ∀ a b : Fin 3, a ≠ b →
      A (ψ ⟨a.val, by omega⟩).1 (ψ ⟨b.val, by omega⟩).1 = 1 := by
    intro a b hab
    rw [adj_equivOfLabeling8 hL]
    have hdec : ∀ x y : Fin 3, x ≠ y →
        canonAdj 8 [Comp.cycle 3, Comp.cycle 5] ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩ ⟨y.val, Nat.lt_trans y.isLt (by decide)⟩ = 1 := by
      decide
    exact hdec a b hab
  have hdisj : ∀ a b : Fin 3, a ≠ b →
      Disjoint (extNbrs A T (ψ ⟨a.val, by omega⟩).1)
        (extNbrs A T (ψ ⟨b.val, by omega⟩).1) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro t hta htb
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
    let va := (ψ ⟨a.val, by omega⟩).1
    let vb := (ψ ⟨b.val, by omega⟩).1
    let vc := (ψ ⟨c.val, by omega⟩).1
    have hvc_ne_r : vc ≠ r := fun he => hroot.v_not_in_S (he ▸ (ψ ⟨c.val, by omega⟩).2)
    have hvc_ne_t : vc ≠ t := by
      have haT := (Finset.mem_filter.mp hta).1
      intro he; exact (Finset.disjoint_left.mp hroot.disjoint) (ψ ⟨c.val, by omega⟩).2 (he ▸ haT)
    have hr_ne_t : r ≠ t := fun he => hroot.v_not_in_T (he ▸ (Finset.mem_filter.mp hta).1)
    have hr_in : r ∈ redCommon A va vb := by
      rw [mem_redCommon]
      exact ⟨(h.symm va r).trans (hroot.red_in_S va (ψ _).2),
        (h.symm vb r).trans (hroot.red_in_S vb (ψ _).2)⟩
    have hc_in : vc ∈ redCommon A va vb := by
      rw [mem_redCommon]
      exact ⟨hK3 a c hca.symm, hK3 b c hcb.symm⟩
    have ht_in : t ∈ redCommon A va vb := by
      rw [mem_redCommon]
      exact ⟨(Finset.mem_filter.mp hta).2, (Finset.mem_filter.mp htb).2⟩
    have hsub : {r, vc, t} ⊆ redCommon A va vb := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : ({r, vc, t} : Finset (Fin 25)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hvc_ne_r.symm, hr_ne_t]),
        Finset.card_pair hvc_ne_t]
    have hcap := h.red_cap va vb (hK3 a b hab)
    rw [← card_redCommon h va vb] at hcap
    have := Finset.card_le_card hsub
    omega
  have hsub : (extNbrs A T (ψ 0).1) ∪ (extNbrs A T (ψ 1).1) ∪ (extNbrs A T (ψ 2).1) ⊆ T := by
    intro t ht
    simp only [Finset.mem_union, extNbrs, Finset.mem_filter] at ht
    rcases ht with (⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩ <;> exact ht
  have hd01 : Disjoint (extNbrs A T (ψ 0).1) (extNbrs A T (ψ 1).1) := hdisj 0 1 (by decide)
  have hd02 : Disjoint (extNbrs A T (ψ 0).1) (extNbrs A T (ψ 2).1) := hdisj 0 2 (by decide)
  have hd12 : Disjoint (extNbrs A T (ψ 1).1) (extNbrs A T (ψ 2).1) := hdisj 1 2 (by decide)
  have hd012 : Disjoint (extNbrs A T (ψ 0).1 ∪ extNbrs A T (ψ 1).1) (extNbrs A T (ψ 2).1) :=
    Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hcardU := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01] at hcardU
  have h0 := hTdeg (ψ 0).1 (ψ 0).2
  have h1 := hTdeg (ψ 1).1 (ψ 1).2
  have h2 := hTdeg (ψ 2).1 (ψ 2).2
  omega

theorem exclude_C4_C4_112 {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hroot : RootPartition A r S T)
    (hT : T.card = 16) (hu_deg : ∀ u, u ≠ r → deg A u = 9)
    (hSdeg : ∀ t ∈ T, (∑ s ∈ S, A t s) = 3)
    {φ : Fin 25 → Fin 8} (hL : ProfileLabeling A S 8 [Comp.cycle 4, Comp.cycle 4] φ) :
    False := by
  let ψ := equivOfLabeling8 hL
  have hpair_le : ∀ a b : Fin 8, a ≠ b →
      ((a.val < 4 ∧ b.val < 4) ∨ (4 ≤ a.val ∧ 4 ≤ b.val)) →
      (extCommon A T (ψ a).1 (ψ b).1 : ℤ) ≤ 1 := by
    intro a b hab hsame
    have hne : (ψ a).1 ≠ (ψ b).1 := fun he => hab (ψ.injective (Subtype.ext he))
    have hdec : (A (ψ a).1 (ψ b).1 = 1) ∨
        (A (ψ a).1 (ψ b).1 = 0 ∧ ∃ c d : Fin 8, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧
          A (ψ a).1 (ψ c).1 = 1 ∧ A (ψ b).1 (ψ c).1 = 1 ∧
          A (ψ a).1 (ψ d).1 = 1 ∧ A (ψ b).1 (ψ d).1 = 1) := by
      have hc : ∀ x y : Fin 8, x ≠ y → ((x.val < 4 ∧ y.val < 4) ∨ (4 ≤ x.val ∧ 4 ≤ y.val)) →
          canonAdj 8 [Comp.cycle 4, Comp.cycle 4] x y = 1 ∨
            (canonAdj 8 [Comp.cycle 4, Comp.cycle 4] x y = 0 ∧ ∃ c d : Fin 8,
              c ≠ d ∧ c ≠ x ∧ c ≠ y ∧ d ≠ x ∧ d ≠ y ∧
              canonAdj 8 [Comp.cycle 4, Comp.cycle 4] x c = 1 ∧
              canonAdj 8 [Comp.cycle 4, Comp.cycle 4] y c = 1 ∧
              canonAdj 8 [Comp.cycle 4, Comp.cycle 4] x d = 1 ∧
              canonAdj 8 [Comp.cycle 4, Comp.cycle 4] y d = 1) := by
        decide
      rcases hc a b hab hsame with hr | ⟨hb, c, d, hcd⟩
      · left; rw [adj_equivOfLabeling8 hL]; exact hr
      · right; refine ⟨by rw [adj_equivOfLabeling8 hL]; exact hb, c, d, ?_⟩
        simp only [ψ, adj_equivOfLabeling8 hL]
        exact hcd
    have hpart := sum_partition S T r hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
      (fun z => A (ψ a).1 z * A z (ψ b).1)
    have hT_eq : (∑ t ∈ T, A (ψ a).1 t * A t (ψ b).1) = (extCommon A T (ψ a).1 (ψ b).1 : ℤ) :=
      (extCommon_eq_sum h T (ψ a).1 (ψ b).1).symm
    have hr1 : A (ψ a).1 r * A r (ψ b).1 = 1 := by
      rw [(h.symm (ψ a).1 r).trans (hroot.red_in_S _ (ψ a).2), hroot.red_in_S _ (ψ b).2, mul_one]
    rw [hT_eq, hr1] at hpart
    rcases hdec with hr | ⟨hb, c, d, hcd, hca, hcb, hda, hdb, hac, hbc, had, hbd⟩
    · have hS0 : 0 ≤ ∑ s ∈ S, A (ψ a).1 s * A s (ψ b).1 :=
        Finset.sum_nonneg (fun s _ => mul_nonneg (entry_nonneg h _ s) (entry_nonneg h s _))
      have hcap := h.red_cap (ψ a).1 (ψ b).1 hr
      unfold common at hcap
      omega
    · have hcS : (ψ c).1 ∈ S := (ψ c).2
      have hdS : (ψ d).1 ∈ S := (ψ d).2
      have hcd_ne : (ψ c).1 ≠ (ψ d).1 := fun he => hcd (ψ.injective (Subtype.ext he))
      have hsub : {(ψ c).1, (ψ d).1} ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hS2 : (2 : ℤ) ≤ ∑ s ∈ S, A (ψ a).1 s * A s (ψ b).1 := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun s _ _ => mul_nonneg (entry_nonneg h (ψ a).1 s) (entry_nonneg h s (ψ b).1))
        rw [Finset.sum_pair hcd_ne, h.symm (ψ c).1 (ψ b).1, h.symm (ψ d).1 (ψ b).1,
          hac, hbc, had, hbd] at hle
        linarith
      have hda9 := hu_deg (ψ a).1 (fun he => hroot.v_not_in_S (he ▸ (ψ a).2))
      have hdb9 := hu_deg (ψ b).1 (fun he => hroot.v_not_in_S (he ▸ (ψ b).2))
      have hcap := blue_pair_capacity h (ψ a).1 (ψ b).1 hne hb
      unfold common at hcap
      omega
  let blockPairs : List (Fin 8 × Fin 8) :=
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
     (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]
  have hbp_le : (∑ p ∈ blockPairs.toFinset, (extCommon A T (ψ p.1).1 (ψ p.2).1 : ℤ)) ≤ 12 := by
    have hlen : blockPairs.toFinset.card = 12 := by decide
    have hpt : ∀ p ∈ blockPairs.toFinset, (extCommon A T (ψ p.1).1 (ψ p.2).1 : ℤ) ≤ 1 := by
      intro p hp
      have hchk : p.1 ≠ p.2 ∧ ((p.1.val < 4 ∧ p.2.val < 4) ∨ (4 ≤ p.1.val ∧ 4 ≤ p.2.val)) := by
        have hp' : p ∈ blockPairs := List.mem_toFinset.mp hp
        revert p hp'; decide
      exact hpair_le p.1 p.2 hchk.1 hchk.2
    have := Finset.sum_le_sum hpt
    simp [hlen] at this
    exact this
  have hsum_comm : (∑ p ∈ blockPairs.toFinset, (extCommon A T (ψ p.1).1 (ψ p.2).1 : ℤ)) =
      ∑ t ∈ T, ∑ p ∈ blockPairs.toFinset, A t (ψ p.1).1 * A t (ψ p.2).1 := by
    have hpt : ∀ p ∈ blockPairs.toFinset,
        (extCommon A T (ψ p.1).1 (ψ p.2).1 : ℤ) =
          ∑ t ∈ T, A t (ψ p.1).1 * A t (ψ p.2).1 := by
      intro p _
      rw [extCommon_eq_sum h T (ψ p.1).1 (ψ p.2).1]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [h.symm (ψ p.1).1 t, h.symm t (ψ p.2).1]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  have ht_ge1 : ∀ t ∈ T, (1 : ℤ) ≤ ∑ p ∈ blockPairs.toFinset, A t (ψ p.1).1 * A t (ψ p.2).1 := by
    intro t ht
    have hsum3 : (∑ s ∈ S, A t s) = 3 := hSdeg t ht
    rw [← sum_equiv_finset S ψ (fun s => A t s)] at hsum3
    let c0 := A t (ψ 0).1 + A t (ψ 1).1 + A t (ψ 2).1 + A t (ψ 3).1
    let c1 := A t (ψ 4).1 + A t (ψ 5).1 + A t (ψ 6).1 + A t (ψ 7).1
    have hsplit8 : (∑ i : Fin 8, A t (ψ i).1) = c0 + c1 := by
      rw [Fin.sum_univ_eight]; dsimp [c0, c1]; ring
    have hbin : ∀ i : Fin 8, A t (ψ i).1 = 0 ∨ A t (ψ i).1 = 1 := fun i => h.binary t (ψ i).1
    have hsq : ∀ i : Fin 8, A t (ψ i).1 * A t (ψ i).1 = A t (ψ i).1 := fun i => by
      rcases hbin i with h0 | h0 <;> simp [h0]
    have hexp : 2 * (∑ p ∈ blockPairs.toFinset, A t (ψ p.1).1 * A t (ψ p.2).1) =
        c0 * (c0 - 1) + c1 * (c1 - 1) := by
      have hbp_eq : (∑ p ∈ blockPairs.toFinset, A t (ψ p.1).1 * A t (ψ p.2).1) =
          A t (ψ 0).1 * A t (ψ 1).1 + A t (ψ 0).1 * A t (ψ 2).1 + A t (ψ 0).1 * A t (ψ 3).1 +
          A t (ψ 1).1 * A t (ψ 2).1 + A t (ψ 1).1 * A t (ψ 3).1 + A t (ψ 2).1 * A t (ψ 3).1 +
          A t (ψ 4).1 * A t (ψ 5).1 + A t (ψ 4).1 * A t (ψ 6).1 + A t (ψ 4).1 * A t (ψ 7).1 +
          A t (ψ 5).1 * A t (ψ 6).1 + A t (ψ 5).1 * A t (ψ 7).1 + A t (ψ 6).1 * A t (ψ 7).1 := by
        have hnd : blockPairs.Nodup := by decide
        rw [List.sum_toFinset _ hnd]
        simp [blockPairs, add_assoc]
      rw [hbp_eq]
      dsimp [c0, c1]
      linear_combination -(hsq 0 + hsq 1 + hsq 2 + hsq 3 + hsq 4 + hsq 5 + hsq 6 + hsq 7)
    have hc0_nn : 0 ≤ c0 := by
      dsimp [c0]
      linarith [entry_nonneg h t (ψ 0).1, entry_nonneg h t (ψ 1).1,
        entry_nonneg h t (ψ 2).1, entry_nonneg h t (ψ 3).1]
    have hc1_nn : 0 ≤ c1 := by
      dsimp [c1]
      linarith [entry_nonneg h t (ψ 4).1, entry_nonneg h t (ψ 5).1,
        entry_nonneg h t (ψ 6).1, entry_nonneg h t (ψ 7).1]
    have hquad : 2 ≤ c0 * (c0 - 1) + c1 * (c1 - 1) := by
      have htot : c0 + c1 = 3 := by omega
      nlinarith [sq_nonneg (c0 - c1)]
    omega
  have hsum_lo : (16 : ℤ) ≤ ∑ t ∈ T, ∑ p ∈ blockPairs.toFinset, A t (ψ p.1).1 * A t (ψ p.2).1 := by
    have := Finset.sum_le_sum ht_ge1
    simp [hT] at this
    exact this
  omega

#print axioms exclude_C3_C5_112
#print axioms exclude_C4_C4_112

/-- Every 112-edge counterexample has an eight-cycle at its unique low vertex. -/
theorem low_cycle_112 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (cap : ∀ u, deg A u ≤ 9) (edges : redEdgeCount A = 112) :
    ∃ (r : Fin 25) (φ : Fin 25 → Fin 8), deg A r = 8 ∧
      (∀ u, u ≠ r → deg A u = 9) ∧
      ProfileLabeling A (redNeighbors A r) 8 [Comp.cycle 8] φ := by
  obtain ⟨r, root, hs, ht, hr, hu, row⟩ := unique_low_setup_112 h cap edges
  obtain ⟨ds, dt⟩ := S_and_T_degrees_112 h root hr hu row
  obtain ⟨cs, φ, cases, lab⟩ := two_reg_profile_112 h root hs (fun s m => (ds s m).1)
  rcases cases with rfl | rfl | rfl
  · exact (exclude_C3_C5_112 h root ht (fun s m => (ds s m).2) lab).elim
  · exact (exclude_C4_C4_112 h root ht hu (fun t m => (dt t m).1) lab).elim
  · exact ⟨r, φ, hr, hu, lab⟩

#print axioms low_cycle_112
end LeapsInBounds.Proofs.BookRamseyOneLow112
