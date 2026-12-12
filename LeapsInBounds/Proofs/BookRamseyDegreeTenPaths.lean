module

public import LeapsInBounds.Proofs.BookRamseyProfileCoverage

@[expose] public section

/-!
# Degree-ten path profile exclusions (`5P₂` and `3P₂ + P₄`)

This module formalizes the elementary matching-saturation argument eliminating
the two non-long-cycle residual root profiles of degree 10 (`5P₂` and
`3P₂ + P₄`), without any Farkas or LRAT certificates.

More generally, `no_degree_ten_three_isolated_P2` proves that no `(3, 10)`-avoiding
25-vertex graph can have a degree-10 root `r` whose red neighbourhood `S` contains
three pairwise disjoint isolated `P₂` components.
-/

namespace LeapsInBounds.Proofs.BookRamseyDegreeTenPaths

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyPaperCounts
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyAttachmentCertificates
open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyProfileTransport
open LeapsInBounds.Proofs.BookRamseyProfileCoverage

/-- The canonical profile `5P₂` of degree 10 (`csP10070`). -/
def profile5P2 : List Comp :=
  [Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2]

/-- The canonical profile `3P₂ + P₄` of degree 10 (`csP10071`). -/
def profile3P2P4 : List Comp :=
  [Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 4]

/-- The six surviving long-cycle canonical profiles of degree 10 (`C₇..C₁₀`). -/
def sixLongCycleProfiles : List (List Comp) :=
  [ [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 7],
    [Comp.path 1, Comp.path 1, Comp.cycle 8],
    [Comp.path 1, Comp.path 2, Comp.cycle 7],
    [Comp.path 1, Comp.cycle 9],
    [Comp.path 2, Comp.cycle 8],
    [Comp.cycle 10] ]

private lemma cH_nonneg {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (S : Finset (Fin 25)) (x y : Fin 25) : 0 ≤ cH A S x y := by
  unfold cH
  exact Finset.sum_nonneg (fun w _ => mul_nonneg (entry_nonneg h x w) (entry_nonneg h w y))

private lemma sum_eq_zero_or_pos_of_nonneg {α : Type*} {s : Finset α} {f g : α → ℤ}
    (hle : ∀ x ∈ s, f x ≤ g x) (hsum : (∑ x ∈ s, g x) ≤ ∑ x ∈ s, f x)
    {x : α} (hx : x ∈ s) : f x = g x := by
  by_contra hne
  have hlt : f x < g x := lt_of_le_of_ne (hle x hx) hne
  have hlt_sum : (∑ y ∈ s, f y) < ∑ y ∈ s, g y :=
    Finset.sum_lt_sum hle ⟨x, hx, hlt⟩
  omega

/-- Any degree-10 root neighbourhood in a `(3, 10)`-avoiding 25-vertex colouring
cannot contain three pairwise disjoint isolated `P₂` components. -/
theorem no_degree_ten_three_isolated_P2 {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {r : Fin 25} {S T : Finset (Fin 25)} (hroot : RootedSetup A r S T)
    (hS : S.card = 10) (u v : Fin 3 → Fin 25)
    (huS : ∀ j, u j ∈ S) (hvS : ∀ j, v j ∈ S) (huv : ∀ j, A (u j) (v j) = 1)
    (hiso : ∀ j, ∀ x ∈ S, x ≠ u j → x ≠ v j → A (u j) x = 0 ∧ A (v j) x = 0)
    (hdisj : ∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j) :
    False := by
  have hTcard : (T.card : ℤ) = 14 := by
    have h1 := card_T hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
    have h2 : (S.card : ℤ) = 10 := by exact_mod_cast hS
    omega
  let rBit : Fin 3 → Fin 25 → ℤ := fun j t => if A t (u j) = 1 ∧ A t (v j) = 1 then 1 else 0
  let B : Fin 3 → Fin 25 → ℤ := fun j t => (1 - A t (u j)) + (1 - A t (v j))
  have hrBit_range : ∀ j t, rBit j t = 0 ∨ rBit j t = 1 := fun j t => by
    dsimp [rBit]; split_ifs <;> omega
  have hB_ge : ∀ j t, 1 - rBit j t ≤ B j t := fun j t => by
    dsimp [rBit, B]
    rcases h.binary t (u j) with hu | hu <;>
      rcases h.binary t (v j) with hv | hv <;>
      simp [hu, hv]
  have hB_range : ∀ j t, 0 ≤ B j t ∧ B j t ≤ 2 := fun j t => by
    dsimp [B]
    rcases h.binary t (u j) with hu0 | hu1 <;>
      rcases h.binary t (v j) with hv0 | hv1 <;> omega
  have hrBit_sum_le : ∀ j : Fin 3, (∑ t ∈ T, rBit j t) ≤ 1 := by
    intro j
    have hrc := red_cap_T_general h (huS j) (hvS j) hroot.red_in_S
      hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover (huv j)
    have hcH := cH_nonneg h S (u j) (v j)
    have heq : (∑ t ∈ T, rBit j t) = ∑ t ∈ T, A t (u j) * A t (v j) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      dsimp [rBit]
      rcases h.binary t (u j) with hu | hu <;>
        rcases h.binary t (v j) with hv | hv <;> simp [hu, hv]
    rw [heq]
    omega
  have hdH_u : ∀ j : Fin 3, dH A S (u j) ≤ 1 := by
    intro j
    unfold dH
    have hsplit : (∑ x ∈ S, A (u j) x) = A (u j) (v j) + ∑ x ∈ S.erase (v j), A (u j) x :=
      (Finset.add_sum_erase S (fun x => A (u j) x) (hvS j)).symm
    have hrest : (∑ x ∈ S.erase (v j), A (u j) x) = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hxS : x ∈ S := Finset.mem_of_mem_erase hx
      have hxv : x ≠ v j := Finset.ne_of_mem_erase hx
      by_cases hxu : x = u j
      · subst x; exact h.loopless _
      · exact (hiso j x hxS hxu hxv).1
    rw [hsplit, hrest, huv j]
    omega
  have hdH_v : ∀ j : Fin 3, dH A S (v j) ≤ 1 := by
    intro j
    unfold dH
    have hsplit : (∑ x ∈ S, A (v j) x) = A (v j) (u j) + ∑ x ∈ S.erase (u j), A (v j) x :=
      (Finset.add_sum_erase S (fun x => A (v j) x) (huS j)).symm
    have hrest : (∑ x ∈ S.erase (u j), A (v j) x) = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hxS : x ∈ S := Finset.mem_of_mem_erase hx
      have hxu : x ≠ u j := Finset.ne_of_mem_erase hx
      by_cases hxv : x = v j
      · subst x; exact h.loopless _
      · exact (hiso j x hxS hxu hxv).2
    rw [hsplit, hrest, h.symm (v j) (u j), huv j]
    omega
  have hblue_cross : ∀ {x y : Fin 25}, x ∈ S → y ∈ S → x ≠ y → A x y = 0 →
      dH A S x ≤ 1 → dH A S y ≤ 1 →
      (∑ t ∈ T, (1 - A t x) * (1 - A t y)) ≤ 3 := by
    intro x y hxS hyS hne hxy hdx hdy
    have hbc := blue_cap_T_general h hxS hyS hne hxy hroot.red_in_S
      hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
    have hcH := cH_nonneg h S x y
    have hSc : (S.card : ℤ) = 10 := by exact_mod_cast hS
    rw [hSc] at hbc
    omega
  have hB_pair : ∀ {i j : Fin 3}, i ≠ j → (∑ t ∈ T, B i t * B j t) ≤ 12 := by
    intro i j hij
    obtain ⟨huu, huv', hvu, hvv⟩ := hdisj i j hij
    have hauu : A (u i) (u j) = 0 := (hiso i (u j) (huS j) huu.symm hvu.symm).1
    have hauv : A (u i) (v j) = 0 := (hiso i (v j) (hvS j) huv'.symm hvv.symm).1
    have havu : A (v i) (u j) = 0 := (hiso i (u j) (huS j) huu.symm hvu.symm).2
    have havv : A (v i) (v j) = 0 := (hiso i (v j) (hvS j) huv'.symm hvv.symm).2
    have h1 := hblue_cross (huS i) (huS j) huu hauu (hdH_u i) (hdH_u j)
    have h2 := hblue_cross (huS i) (hvS j) huv' hauv (hdH_u i) (hdH_v j)
    have h3 := hblue_cross (hvS i) (huS j) hvu havu (hdH_v i) (hdH_u j)
    have h4 := hblue_cross (hvS i) (hvS j) hvv havv (hdH_v i) (hdH_v j)
    have hexp : ∀ t, B i t * B j t =
        (1 - A t (u i)) * (1 - A t (u j)) + (1 - A t (u i)) * (1 - A t (v j)) +
        (1 - A t (v i)) * (1 - A t (u j)) + (1 - A t (v i)) * (1 - A t (v j)) := by
      intro t; dsimp [B]; ring
    rw [Finset.sum_congr rfl (fun t _ => hexp t)]
    simp only [Finset.sum_add_distrib]
    omega
  have hB01 := hB_pair (show (0 : Fin 3) ≠ 1 by decide)
  have hB02 := hB_pair (show (0 : Fin 3) ≠ 2 by decide)
  have hB12 := hB_pair (show (1 : Fin 3) ≠ 2 by decide)
  let lhs : Fin 25 → ℤ := fun t =>
    (1 - rBit 0 t) * (1 - rBit 1 t) + (1 - rBit 0 t) * (1 - rBit 2 t) +
      (1 - rBit 1 t) * (1 - rBit 2 t)
  let rhs : Fin 25 → ℤ := fun t => B 0 t * B 1 t + B 0 t * B 2 t + B 1 t * B 2 t
  let R : Fin 25 → ℤ := fun t => rBit 0 t + rBit 1 t + rBit 2 t
  let q : Fin 25 → ℤ := fun t => rBit 0 t * rBit 1 t + rBit 0 t * rBit 2 t + rBit 1 t * rBit 2 t
  have hle_pt : ∀ t ∈ T, lhs t ≤ rhs t := by
    intro t _
    have h01 := mul_le_mul (hB_ge 0 t) (hB_ge 1 t) (by have := hrBit_range 1 t; omega) (hB_range 0 t).1
    have h02 := mul_le_mul (hB_ge 0 t) (hB_ge 2 t) (by have := hrBit_range 2 t; omega) (hB_range 0 t).1
    have h12 := mul_le_mul (hB_ge 1 t) (hB_ge 2 t) (by have := hrBit_range 2 t; omega) (hB_range 1 t).1
    dsimp [lhs, rhs]; omega
  have hid_pt : ∀ t, lhs t = 3 - 2 * R t + q t := by
    intro t; dsimp [lhs, R, q]; ring
  have hq_nonneg : ∀ t, 0 ≤ q t := fun t => by
    rcases hrBit_range 0 t with h0 | h0 <;>
      rcases hrBit_range 1 t with h1 | h1 <;>
      rcases hrBit_range 2 t with h2 | h2 <;>
      simp [q, h0, h1, h2]
  have hR_sum_le : (∑ t ∈ T, R t) ≤ 3 := by
    have h0 := hrBit_sum_le 0
    have h1 := hrBit_sum_le 1
    have h2 := hrBit_sum_le 2
    have hsp : (∑ t ∈ T, R t) = (∑ t ∈ T, rBit 0 t) + (∑ t ∈ T, rBit 1 t) + (∑ t ∈ T, rBit 2 t) := by
      dsimp [R]; simp only [Finset.sum_add_distrib]
    omega
  have hrhs_sum_le : (∑ t ∈ T, rhs t) ≤ 36 := by
    have hsp : (∑ t ∈ T, rhs t) = (∑ t ∈ T, B 0 t * B 1 t) + (∑ t ∈ T, B 0 t * B 2 t) +
        (∑ t ∈ T, B 1 t * B 2 t) := by
      dsimp [rhs]; simp only [Finset.sum_add_distrib]
    omega
  have hlhs_sum : (∑ t ∈ T, lhs t) = 42 - 2 * (∑ t ∈ T, R t) + (∑ t ∈ T, q t) := by
    rw [Finset.sum_congr rfl (fun t _ => hid_pt t)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hTcard]
    ring
  have hlhs_le_rhs : (∑ t ∈ T, lhs t) ≤ ∑ t ∈ T, rhs t := Finset.sum_le_sum hle_pt
  have hq_sum_nonneg : 0 ≤ ∑ t ∈ T, q t := Finset.sum_nonneg (fun t _ => hq_nonneg t)
  have hR_sum_eq : (∑ t ∈ T, R t) = 3 := by omega
  have hq_sum_eq : (∑ t ∈ T, q t) = 0 := by omega
  have hrhs_sum_eq : (∑ t ∈ T, rhs t) = 36 := by omega
  have hlhs_sum_eq : (∑ t ∈ T, lhs t) = 36 := by omega
  -- Find a vertex `t0 ∈ T` where `R t0 ≥ 1`, hence some `j0` has `rBit j0 t0 = 1`.
  have hex_t0 : ∃ t0 ∈ T, 1 ≤ R t0 := by
    by_contra! hnone
    have hle0 : ∀ t ∈ T, R t ≤ 0 := fun t ht => by have := hnone t ht; omega
    have hsum0 : (∑ t ∈ T, R t) ≤ 0 := Finset.sum_nonpos hle0
    omega
  obtain ⟨t0, ht0T, ht0R⟩ := hex_t0
  have hex_j0 : ∃ j0 : Fin 3, rBit j0 t0 = 1 := by
    have hr0 := hrBit_range 0 t0
    have hr1 := hrBit_range 1 t0
    have hr2 := hrBit_range 2 t0
    dsimp [R] at ht0R
    rcases hr0 with h0 | h0
    · rcases hr1 with h1 | h1
      · rcases hr2 with h2 | h2
        · omega
        · exact ⟨2, h2⟩
      · exact ⟨1, h1⟩
    · exact ⟨0, h0⟩
  obtain ⟨j0, hj0⟩ := hex_j0
  have hu0_t0 : A t0 (u j0) = 1 := by
    dsimp [rBit] at hj0; split_ifs at hj0 with hp <;> [exact hp.1; omega]
  have hv0_t0 : A t0 (v j0) = 1 := by
    dsimp [rBit] at hj0; split_ifs at hj0 with hp <;> [exact hp.2; omega]
  -- At every `t ∈ T`, `q t = 0` and `lhs t = rhs t`.
  have hq_zero : ∀ t ∈ T, q t = 0 := fun t ht => by
    have hsum0 : (∑ x ∈ T, q x) ≤ ∑ _x ∈ T, (0 : ℤ) := by
      simp [hq_sum_eq]
    have hle := sum_eq_zero_or_pos_of_nonneg (fun x _ => hq_nonneg x) hsum0 ht
    exact hle.symm
  have hlhs_eq : ∀ t ∈ T, lhs t = rhs t := fun t ht =>
    sum_eq_zero_or_pos_of_nonneg hle_pt (by rw [hlhs_sum_eq, hrhs_sum_eq]) ht
  -- Every `t ∈ T` adjacent to `t0` cannot have `rBit j0 t = 1`, hence has `B j0 t = 1`.
  have h_red_att : ∀ t ∈ T, A t0 t = 1 → A t (u j0) = 1 ∨ A t (v j0) = 1 := by
    intro t htT ht0t
    have hne_t : t ≠ t0 := fun heq => by rw [← heq, h.loopless t] at ht0t; omega
    have hrj0_zero : rBit j0 t = 0 := by
      by_contra hnz
      have hr1 : rBit j0 t = 1 := by
        rcases hrBit_range j0 t with h0 | h1; exact absurd h0 hnz; exact h1
      have hut : A t (u j0) = 1 := by
        dsimp [rBit] at hr1; split_ifs at hr1 with hp <;> [exact hp.1; omega]
      have hvt : A t (v j0) = 1 := by
        dsimp [rBit] at hr1; split_ifs at hr1 with hp <;> [exact hp.2; omega]
      have hr_u : A (u j0) r * A r (v j0) = 1 := by
        rw [h.symm (u j0) r, hroot.red_in_S _ (huS j0), hroot.red_in_S _ (hvS j0)]; ring
      have ht0_u : A (u j0) t0 * A t0 (v j0) = 1 := by
        rw [h.symm (u j0) t0, hu0_t0, hv0_t0]; ring
      have ht_u : A (u j0) t * A t (v j0) = 1 := by
        rw [h.symm (u j0) t, hut, hvt]; ring
      have hr_ne_t0 : r ≠ t0 := fun heq => hroot.v_not_in_T (heq ▸ ht0T)
      have hr_ne_t : r ≠ t := fun heq => hroot.v_not_in_T (heq ▸ htT)
      have hsub : (∑ x ∈ ({r, t0, t} : Finset (Fin 25)), A (u j0) x * A x (v j0)) ≤
          common A (u j0) (v j0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => mul_nonneg (entry_nonneg h _ x) (entry_nonneg h x _))
      rw [Finset.sum_insert (by simp [hr_ne_t0, hr_ne_t]),
        Finset.sum_insert (by simp [hne_t.symm]), Finset.sum_singleton] at hsub
      have hcap := h.red_cap (u j0) (v j0) (huv j0)
      omega
    have hqt := hq_zero t htT
    have hex_i : ∃ i : Fin 3, i ≠ j0 ∧ rBit i t = 0 := by
      have hr0 := hrBit_range 0 t
      have hr1 := hrBit_range 1 t
      have hr2 := hrBit_range 2 t
      dsimp [q] at hqt
      fin_cases j0
      · rcases hr1 with h1 | h1; exact ⟨1, by decide, h1⟩
        rcases hr2 with h2 | h2; exact ⟨2, by decide, h2⟩
        exfalso; simp [h1, h2] at hqt; omega
      · rcases hr0 with h0 | h0; exact ⟨0, by decide, h0⟩
        rcases hr2 with h2 | h2; exact ⟨2, by decide, h2⟩
        exfalso; simp [h0, h2] at hqt; omega
      · rcases hr0 with h0 | h0; exact ⟨0, by decide, h0⟩
        rcases hr1 with h1 | h1; exact ⟨1, by decide, h1⟩
        exfalso; simp [h0, h1] at hqt; omega
    obtain ⟨i, hij, hri⟩ := hex_i
    have hpair_eq : B i t * B j0 t = (1 - rBit i t) * (1 - rBit j0 t) := by
      have h01 := mul_le_mul (hB_ge 0 t) (hB_ge 1 t) (by have := hrBit_range 1 t; omega) (hB_range 0 t).1
      have h02 := mul_le_mul (hB_ge 0 t) (hB_ge 2 t) (by have := hrBit_range 2 t; omega) (hB_range 0 t).1
      have h12 := mul_le_mul (hB_ge 1 t) (hB_ge 2 t) (by have := hrBit_range 2 t; omega) (hB_range 1 t).1
      have hlrt := hlhs_eq t htT
      dsimp [lhs, rhs] at hlrt
      have e01 : B 0 t * B 1 t = (1 - rBit 0 t) * (1 - rBit 1 t) := by linarith only [h01, h02, h12, hlrt]
      have e02 : B 0 t * B 2 t = (1 - rBit 0 t) * (1 - rBit 2 t) := by linarith only [h01, h02, h12, hlrt]
      have e12 : B 1 t * B 2 t = (1 - rBit 1 t) * (1 - rBit 2 t) := by linarith only [h01, h02, h12, hlrt]
      fin_cases i <;> fin_cases j0 <;> dsimp only
      · exact absurd rfl hij
      · exact e01
      · exact e02
      · rw [mul_comm (B _ t)]; exact e01.trans (mul_comm _ _)
      · exact absurd rfl hij
      · exact e12
      · rw [mul_comm (B _ t)]; exact e02.trans (mul_comm _ _)
      · rw [mul_comm (B _ t)]; exact e12.trans (mul_comm _ _)
      · exact absurd rfl hij
    rw [hri, hrj0_zero] at hpair_eq
    have hBi_ge := hB_ge i t
    rw [hri] at hBi_ge
    have hBi := hB_range i t
    have hBj0 := hB_range j0 t
    have hBj0_one : B j0 t = 1 := by nlinarith only [hpair_eq, hBi_ge, hBi.2, hBj0.1, hBj0.2]
    dsimp [B] at hBj0_one
    rcases h.binary t (u j0) with hu0 | hu1
    · rcases h.binary t (v j0) with hv0 | hv1
      · omega
      · exact Or.inr hv1
    · exact Or.inl hu1
  -- Bound the T-degree of `t0` from above by 2.
  have ht0_Tdeg_le : (∑ t ∈ T, A t0 t) ≤ 2 := by
    have hpt : ∀ t ∈ T, A t0 t ≤ A t0 t * A t (u j0) + A t0 t * A t (v j0) := by
      intro t htT
      rcases h.binary t0 t with h0 | h1
      · have hnn1 : 0 ≤ A t0 t * A t (u j0) := mul_nonneg (entry_nonneg h _ _) (entry_nonneg h _ _)
        have hnn2 : 0 ≤ A t0 t * A t (v j0) := mul_nonneg (entry_nonneg h _ _) (entry_nonneg h _ _)
        omega
      · rcases h_red_att t htT h1 with hu1 | hv1
        · have hnn2 : 0 ≤ A t (v j0) := entry_nonneg h t (v j0)
          rw [h1, hu1]; linarith
        · have hnn1 : 0 ≤ A t (u j0) := entry_nonneg h t (u j0)
          rw [h1, hv1]; linarith
    have hsum_le : (∑ t ∈ T, A t0 t) ≤
        (∑ t ∈ T, A t0 t * A t (u j0)) + (∑ t ∈ T, A t0 t * A t (v j0)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hpt
    have hcap_u : (∑ t ∈ T, A t0 t * A t (u j0)) ≤ 1 := by
      have hvT : v j0 ∉ T := fun hm => Finset.disjoint_left.mp hroot.disjoint (hvS j0) hm
      have hsub : (∑ t ∈ insert (v j0) T, A t0 t * A t (u j0)) ≤ common A t0 (u j0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => mul_nonneg (entry_nonneg h _ x) (entry_nonneg h x _))
      rw [Finset.sum_insert hvT, hv0_t0, h.symm (v j0) (u j0), huv j0] at hsub
      have hrc := h.red_cap t0 (u j0) hu0_t0
      omega
    have hcap_v : (∑ t ∈ T, A t0 t * A t (v j0)) ≤ 1 := by
      have huT : u j0 ∉ T := fun hm => Finset.disjoint_left.mp hroot.disjoint (huS j0) hm
      have hsub : (∑ t ∈ insert (u j0) T, A t0 t * A t (v j0)) ≤ common A t0 (v j0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => mul_nonneg (entry_nonneg h _ x) (entry_nonneg h x _))
      rw [Finset.sum_insert huT, hu0_t0, huv j0] at hsub
      have hrc := h.red_cap t0 (v j0) hv0_t0
      omega
    omega
  -- Blue spine `(r, t0)` forces at least 4 T-neighbours of `t0`.
  have hr_ne_t0 : r ≠ t0 := fun heq => hroot.v_not_in_T (heq ▸ ht0T)
  have hblue_rt0 : A r t0 = 0 := hroot.blue_in_T t0 ht0T
  have hbc := blue_pair_capacity h r t0 hr_ne_t0 hblue_rt0
  have hcomm_rt0 : common A r t0 = dH A S t0 := by
    have hpart := sum_partition S T r hroot.v_not_in_S hroot.v_not_in_T
      hroot.disjoint hroot.cover (fun x => A r x * A x t0)
    have hr0 : A r r * A r t0 = 0 := by rw [h.loopless r]; ring
    have hS_eq : (∑ x ∈ S, A r x * A x t0) = dH A S t0 := by
      unfold dH
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [hroot.red_in_S x hx, one_mul, h.symm x t0]
    have hT_eq : (∑ x ∈ T, A r x * A x t0) = 0 :=
      Finset.sum_eq_zero (fun x hx => by rw [hroot.blue_in_T x hx, zero_mul])
    unfold common
    rw [hpart, hr0, hS_eq, hT_eq]
    ring
  have hdeg_r : deg A r = 10 := by
    have hpart := sum_partition S T r hroot.v_not_in_S hroot.v_not_in_T
      hroot.disjoint hroot.cover (fun x => A r x)
    have hS_eq : (∑ x ∈ S, A r x) = (S.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun x hx => hroot.red_in_S x hx), Finset.sum_const, nsmul_eq_mul, mul_one]
    have hT_eq : (∑ x ∈ T, A r x) = 0 :=
      Finset.sum_eq_zero (fun x hx => hroot.blue_in_T x hx)
    have hSc : (S.card : ℤ) = 10 := by exact_mod_cast hS
    unfold deg
    rw [hpart, h.loopless r, hS_eq, hT_eq, hSc]
    ring
  have hdeg_t0 := deg_partition h hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover (u := t0)
  have ht0_r : A t0 r = 0 := (h.symm t0 r).trans hblue_rt0
  have hT_symm : (∑ t ∈ T, A t t0) = ∑ t ∈ T, A t0 t :=
    Finset.sum_congr rfl (fun t _ => h.symm t t0)
  omega

private theorem canonAdj_5P2_edge : ∀ j : Fin 3,
    canonAdj 10 profile5P2 ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ = 1 := by
  decide

private theorem canonAdj_5P2_iso : ∀ (j : Fin 3) (y : Fin 10),
    y.val ≠ 2 * j.val → y.val ≠ 2 * j.val + 1 →
    canonAdj 10 profile5P2 ⟨2 * j.val, by omega⟩ y = 0 ∧
    canonAdj 10 profile5P2 ⟨2 * j.val + 1, by omega⟩ y = 0 := by
  decide

private theorem canonAdj_3P2_P4_edge : ∀ j : Fin 3,
    canonAdj 10 profile3P2P4 ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ = 1 := by
  decide

private theorem canonAdj_3P2_P4_iso : ∀ (j : Fin 3) (y : Fin 10),
    y.val ≠ 2 * j.val → y.val ≠ 2 * j.val + 1 →
    canonAdj 10 profile3P2P4 ⟨2 * j.val, by omega⟩ y = 0 ∧
    canonAdj 10 profile3P2P4 ⟨2 * j.val + 1, by omega⟩ y = 0 := by
  decide

private theorem exclude_three_p2_of_canon {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {r : Fin 25} {S T : Finset (Fin 25)} (hroot : RootedSetup A r S T)
    (hS : S.card = 10) {cs : List Comp} {φ : Fin 25 → Fin 10}
    (L : ProfileLabeling A S 10 cs φ)
    (hedge : ∀ j : Fin 3, canonAdj 10 cs ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ = 1)
    (hiso_c : ∀ (j : Fin 3) (y : Fin 10),
      y.val ≠ 2 * j.val → y.val ≠ 2 * j.val + 1 →
      canonAdj 10 cs ⟨2 * j.val, by omega⟩ y = 0 ∧
      canonAdj 10 cs ⟨2 * j.val + 1, by omega⟩ y = 0) :
    False := by
  let ψ : Fin 10 → Fin 25 := fun y => Classical.choose (L.surj y)
  have hψS : ∀ y, ψ y ∈ S := fun y => (Classical.choose_spec (L.surj y)).1
  have hφψ : ∀ y, φ (ψ y) = y := fun y => (Classical.choose_spec (L.surj y)).2
  have hψ_inj : Function.Injective ψ := fun y1 y2 heq => by
    have := congrArg φ heq
    rwa [hφψ y1, hφψ y2] at this
  let u : Fin 3 → Fin 25 := fun j => ψ ⟨2 * j.val, by omega⟩
  let v : Fin 3 → Fin 25 := fun j => ψ ⟨2 * j.val + 1, by omega⟩
  refine no_degree_ten_three_isolated_P2 h hroot hS u v
    (fun j => hψS _) (fun j => hψS _) ?_ ?_ ?_
  · intro j
    rw [L.adj (u j) (hψS _) (v j) (hψS _), hφψ, hφψ]
    exact hedge j
  · intro j x hxS hxu hxv
    have hne1 : (φ x).val ≠ 2 * j.val := fun heq => by
      apply hxu
      apply L.inj x hxS (u j) (hψS _)
      rw [hφψ]
      exact Fin.ext heq
    have hne2 : (φ x).val ≠ 2 * j.val + 1 := fun heq => by
      apply hxv
      apply L.inj x hxS (v j) (hψS _)
      rw [hφψ]
      exact Fin.ext heq
    rw [L.adj (u j) (hψS _) x hxS, L.adj (v j) (hψS _) x hxS, hφψ, hφψ]
    exact hiso_c j (φ x) hne1 hne2
  · intro i j hij
    have hij' : i.val ≠ j.val := fun h' => hij (Fin.ext h')
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
      have hval := congrArg Fin.val (hψ_inj heq) <;> dsimp at hval <;> omega

/-- **Degree-10 `5P₂` exclusion.** -/
theorem exclude_profile_5P2 {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {r : Fin 25} {S T : Finset (Fin 25)} (hroot : RootedSetup A r S T)
    (hS : S.card = 10) {φ : Fin 25 → Fin 10}
    (L : ProfileLabeling A S 10 profile5P2 φ) : False :=
  exclude_three_p2_of_canon h hroot hS L canonAdj_5P2_edge canonAdj_5P2_iso

/-- **Degree-10 `3P₂ + P₄` exclusion.** -/
theorem exclude_profile_3P2_P4 {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {r : Fin 25} {S T : Finset (Fin 25)} (hroot : RootedSetup A r S T)
    (hS : S.card = 10) {φ : Fin 25 → Fin 10}
    (L : ProfileLabeling A S 10 profile3P2P4 φ) : False :=
  exclude_three_p2_of_canon h hroot hS L canonAdj_3P2_P4_edge canonAdj_3P2_P4_iso

/-- **Reduction of degree 10 to the six long-cycle profiles**, parameterized by
the maximum-degree ceiling `≤ 10` and the 98-profile certificate exclusion. -/
theorem degree_ten_in_six_long_cycles_of_certs {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (hmax : ∀ u, deg A u ≤ 10)
    (hcert98 : ∀ cs ∈ profiles 10,
      cs ∉ profile5P2 :: profile3P2P4 :: sixLongCycleProfiles →
      InternalExcludedCanon 10 cs ∨ HandExcludedCanon 10 cs ∨ CanonicalSeparating 10 cs (14 : ℕ))
    (r : Fin 25) (hr : deg A r = 10) :
    ∃ (cs : List Comp) (φ : Fin 25 → Fin 10),
      cs ∈ sixLongCycleProfiles ∧ ProfileLabeling A (redNeighbors A r) 10 cs φ := by
  let S : Finset (Fin 25) := redNeighbors A r
  let T : Finset (Fin 25) := Finset.univ \ insert r S
  have hScard : S.card = 10 := by
    have hc := card_redNeighbors h r
    have h1 : ((redNeighbors A r).card : ℤ) = 10 := by omega
    exact_mod_cast h1
  have hrS : r ∉ S := by
    intro hm
    have h0 := mem_redNeighbors.mp hm
    rw [h.loopless r] at h0
    omega
  have hroot : RootedSetup A r S T := by
    refine ⟨?_, ?_, hrS, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact mem_redNeighbors.mp hx
    · intro z hz
      simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and] at hz
      have hzS : z ∉ S := fun hm => hz (Or.inr hm)
      rcases h.binary r z with h0 | h1
      · exact h0
      · exact absurd (mem_redNeighbors.mpr h1) hzS
    · simp [T]
    · rw [Finset.disjoint_left]
      intro x hxS hxT
      simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and] at hxT
      exact hxT (Or.inr hxS)
    · ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hx : x = r
      · exact Or.inl hx
      · by_cases hxS : x ∈ S
        · exact Or.inr (Or.inl hxS)
        · refine Or.inr (Or.inr ?_); simp [T, hx, hxS]
    · intro u
      have h2 : (S.card : ℤ) = 10 := by exact_mod_cast hScard
      rw [h2]
      exact hmax u
  obtain ⟨cs, φ, hcs, L⟩ := profileCoverage (d := 10) (by decide) A r S T h hroot hScard
  by_cases hsix : cs ∈ sixLongCycleProfiles
  · exact ⟨cs, φ, hsix, L⟩
  · by_cases h5 : cs = profile5P2
    · subst h5; exact False.elim (exclude_profile_5P2 h hroot hScard L)
    · by_cases h3 : cs = profile3P2P4
      · subst h3; exact False.elim (exclude_profile_3P2_P4 h hroot hScard L)
      · have hnot8 : cs ∉ profile5P2 :: profile3P2P4 :: sixLongCycleProfiles := by
          simp only [List.mem_cons]
          rintro (rfl | rfl | hm)
          · exact h5 rfl
          · exact h3 rfl
          · exact hsix hm
        exfalso
        have hTcard : T.card = 14 := by
          have h1 := card_T hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
          have h2 : (S.card : ℤ) = 10 := by exact_mod_cast hScard
          omega
        rcases hcert98 cs hcs hnot8 with hint | hhand | hsep
        · exact not_internalExcluded h hroot.red_in_S ((internalExcluded_iff L).mpr hint)
        · exact not_handExcluded h hroot.red_in_S hroot.v_not_in_S hroot.v_not_in_T
            hroot.disjoint hroot.cover ((handExcluded_iff L).mpr hhand)
        · have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨wt, hwt⟩ := hasSeparatingWeights_of_labeling L (hTcard ▸ hsep)
          exact exclude_of_weighted_certificate h hroot hTne wt hwt

#print axioms no_degree_ten_three_isolated_P2
#print axioms exclude_profile_5P2
#print axioms exclude_profile_3P2_P4
#print axioms degree_ten_in_six_long_cycles_of_certs

end LeapsInBounds.Proofs.BookRamseyDegreeTenPaths
