module

public import LeapsInBounds.Proofs.BookRamseyDegreeTenPaths
public import LeapsInBounds.Proofs.BookRamseyMinSeven
public import LeapsInBounds.Proofs.WeightedEdgeCover

@[expose] public section

/-!
# Degree-ten long-cycle three-bit defect inequality and weighted edge-cover bridge

Formalizes PR #11's local three-bit deficit inequality on long induced cycle components
`C_L` (`L ∈ {7, 8, 9, 10}`) in a degree-10 rooted `(3, 10)`-avoiding 25-vertex graph:

  `n000 + n111 ≤ 9 - deg A (cyc i)`

yielding `deg A (cyc i) ≤ 9` without assuming other degree-10 roots have the same
profile, exact `m_{i,j}` bounds at cyclic distances `1, 2, ≥ 3`, extra-vertex attachment
bounds, and the bridge from any anchored degree-10 root `(K, M)` to
`WeightedEdgeCover.Realized` / `checkCert_sound` matching PR #14's `replay_long.py`.
-/

namespace LeapsInBounds.Proofs.BookRamseyDegreeTenCycles

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyPaperCounts
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyProfileTransport
open LeapsInBounds.Proofs.BookRamseyMinSeven
open LeapsInBounds.Proofs.WeightedEdgeCover

/-! ## Local cycle index helpers -/

def nextL {L : ℕ} (_hL : 7 ≤ L) (i : Fin L) : Fin L :=
  ⟨if i.val + 1 < L then i.val + 1 else 0, by split_ifs <;> omega⟩

def prevL {L : ℕ} (hL : 7 ≤ L) (i : Fin L) : Fin L :=
  ⟨if i.val = 0 then L - 1 else i.val - 1, by split_ifs <;> omega⟩

theorem nextL_ne_self {L : ℕ} (hL : 7 ≤ L) (i : Fin L) : nextL hL i ≠ i := by
  intro he
  have hval := congrArg Fin.val he
  dsimp [nextL] at hval
  have hi := i.isLt
  split_ifs at hval <;> omega

theorem prevL_ne_self {L : ℕ} (hL : 7 ≤ L) (i : Fin L) : prevL hL i ≠ i := by
  intro he
  have hval := congrArg Fin.val he
  dsimp [prevL] at hval
  have hi := i.isLt
  split_ifs at hval <;> omega

theorem prevL_ne_nextL {L : ℕ} (hL : 7 ≤ L) (i : Fin L) :
    prevL hL i ≠ nextL hL i := by
  intro he
  have hval := congrArg Fin.val he
  dsimp [prevL, nextL] at hval
  have hi := i.isLt
  split_ifs at hval <;> omega

theorem nextL_prevL {L : ℕ} (hL : 7 ≤ L) (i : Fin L) :
    nextL hL (prevL hL i) = i := by
  apply Fin.ext
  dsimp [nextL, prevL]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    split_ifs <;> omega
  · simp only [h0, ↓reduceIte]
    split_ifs <;> omega

theorem prevL_nextL {L : ℕ} (hL : 7 ≤ L) (i : Fin L) :
    prevL hL (nextL hL i) = i := by
  apply Fin.ext
  dsimp [prevL, nextL]
  have hi := i.isLt
  by_cases h1 : i.val + 1 < L
  · simp [h1]
  · simp [h1]
    omega

/-! ## Induced cycle component setup and three-bit defect inequality -/

structure CycleComponent (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (L : ℕ) where
  hL : 7 ≤ L
  cyc : Fin L → Fin 25
  memS : ∀ i : Fin L, cyc i ∈ S
  inj : Function.Injective cyc
  adjS : ∀ (i : Fin L) (u : Fin 25), u ∈ S →
    (A (cyc i) u = 1 ↔ u = cyc (prevL hL i) ∨ u = cyc (nextL hL i))

def extNbrs (A : Fin 25 → Fin 25 → ℤ) (T : Finset (Fin 25)) (u : Fin 25) : Finset (Fin 25) :=
  T.filter (fun t => A u t = 1)

def extCommon (A : Fin 25 → Fin 25 → ℤ) (T : Finset (Fin 25)) (u v : Fin 25) : ℕ :=
  (extNbrs A T u ∩ extNbrs A T v).card

private theorem sum_equiv_finset {n : ℕ} (S : Finset (Fin 25))
    (α : Fin n ≃ {u // u ∈ S}) (f : Fin 25 → ℤ) :
    (∑ i : Fin n, f (α i).1) = ∑ u ∈ S, f u :=
  Finset.sum_bij (fun i _ => (α i).1) (fun i _ => (α i).2)
    (fun i₁ _ i₂ _ he => α.injective (Subtype.ext he))
    (fun u hu => ⟨α.symm ⟨u, hu⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ => rfl)

private theorem sum_filter_one_eq_card {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, f x = 0 ∨ f x = 1) :
    (∑ x ∈ s, f x) = ((s.filter (fun x => f x = 1)).card : ℤ) := by
  have hterm : ∀ x ∈ s, f x = if f x = 1 then (1 : ℤ) else 0 := by
    intro x hx
    rcases hf x hx <;> simp [*]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  simp

private theorem sum_S_cycle {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {L : ℕ}
    (h : Avoiding 2 9 A) (C : CycleComponent A S L) (i : Fin L) :
    (∑ u ∈ S, A (C.cyc i) u) = 2 := by
  have hL7 := C.hL
  rw [sum_filter_one_eq_card S (A (C.cyc i)) (fun u _ => h.binary (C.cyc i) u)]
  have hfilt : S.filter (fun u => A (C.cyc i) u = 1) =
      {C.cyc (prevL C.hL i), C.cyc (nextL C.hL i)} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨huS, hadj⟩
      exact (C.adjS i u huS).mp hadj
    · rintro (rfl | rfl)
      · exact ⟨C.memS _, (C.adjS i _ (C.memS _)).mpr (Or.inl rfl)⟩
      · exact ⟨C.memS _, (C.adjS i _ (C.memS _)).mpr (Or.inr rfl)⟩
  have hne : C.cyc (prevL C.hL i) ≠ C.cyc (nextL C.hL i) := fun he =>
    prevL_ne_nextL C.hL i (C.inj he)
  rw [hfilt, Finset.card_pair hne]
  norm_num

theorem extNbrs_card_cycle {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T) {L : ℕ}
    (C : CycleComponent A S L) (i : Fin L) :
    ((extNbrs A T (C.cyc i)).card : ℤ) = deg A (C.cyc i) - 3 := by
  have hpart := deg_partition h hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
    (u := C.cyc i)
  unfold dH at hpart
  have hr : A (C.cyc i) r = 1 := (h.symm (C.cyc i) r).trans (hroot.red_in_S _ (C.memS i))
  have hS_sum : (∑ s ∈ S, A (C.cyc i) s) = 2 := sum_S_cycle h C i
  have hT_symm : (∑ z ∈ T, A z (C.cyc i)) = ∑ t ∈ T, A (C.cyc i) t :=
    Finset.sum_congr rfl (fun t _ => h.symm t (C.cyc i))
  have hT_sum : (∑ t ∈ T, A (C.cyc i) t) = ((extNbrs A T (C.cyc i)).card : ℤ) := by
    unfold extNbrs
    exact sum_filter_one_eq_card T (A (C.cyc i)) (fun t _ => h.binary (C.cyc i) t)
  omega

theorem extCommon_eq_sum {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (T : Finset (Fin 25)) (u v : Fin 25) :
    (extCommon A T u v : ℤ) = ∑ t ∈ T, A u t * A t v := by
  unfold extCommon extNbrs
  have hfilt : T.filter (fun t => A u t = 1) ∩ T.filter (fun t => A v t = 1) =
      T.filter (fun t => A u t * A t v = 1) := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_filter]
    rw [h.symm t v]
    rcases h.binary u t <;> rcases h.binary v t <;> simp [*]
  rw [hfilt]
  refine (sum_filter_one_eq_card T (fun t => A u t * A t v) (fun t _ => ?_)).symm
  rcases h.binary u t <;> rcases h.binary t v <;> simp [*]

private theorem common_decomp_root {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T)
    {u v : Fin 25} (huS : u ∈ S) (hvS : v ∈ S) :
    common A u v = 1 + (∑ s ∈ S, A u s * A s v) + (extCommon A T u v : ℤ) := by
  have hpart := sum_partition S T r hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
    (fun z => A u z * A z v)
  have hr : A u r * A r v = 1 := by
    have hru : A u r = 1 := (h.symm u r).trans (hroot.red_in_S u huS)
    have hrv : A r v = 1 := hroot.red_in_S v hvS
    rw [hru, hrv]
    norm_num
  unfold common
  rw [hpart, hr, extCommon_eq_sum h T u v]

private theorem sum_S_prod_nonneg {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (S : Finset (Fin 25)) (u v : Fin 25) :
    0 ≤ ∑ s ∈ S, A u s * A s v :=
  Finset.sum_nonneg (fun s _ => mul_nonneg (entry_nonneg h u s) (entry_nonneg h s v))

theorem cycle_extCommon_adj_le {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T) {L : ℕ}
    (C : CycleComponent A S L) {i j : Fin L}
    (hadj : A (C.cyc i) (C.cyc j) = 1) :
    (extCommon A T (C.cyc i) (C.cyc j) : ℤ) ≤ 1 := by
  have hdec := common_decomp_root h hroot (C.memS i) (C.memS j)
  have hcap := h.red_cap (C.cyc i) (C.cyc j) hadj
  have hnn := sum_S_prod_nonneg h S (C.cyc i) (C.cyc j)
  omega

theorem cycle_extCommon_nonadj_le {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T) {L : ℕ}
    (C : CycleComponent A S L) {i j : Fin L} (hne : i ≠ j)
    (hblue : A (C.cyc i) (C.cyc j) = 0) :
    (extCommon A T (C.cyc i) (C.cyc j) : ℤ) ≤ deg A (C.cyc i) + deg A (C.cyc j) - 15 := by
  have hdec := common_decomp_root h hroot (C.memS i) (C.memS j)
  have hne' : C.cyc i ≠ C.cyc j := fun he => hne (C.inj he)
  have hb := blue_pair_red_common (A := A) 2 9 (C.cyc i) (C.cyc j) hne' hblue
  norm_num at hb
  have hdn := deficit_nonnegative h (C.cyc i) (C.cyc j)
  have hnn := sum_S_prod_nonneg h S (C.cyc i) (C.cyc j)
  omega

theorem cycle_extCommon_dist2_le {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T) {L : ℕ}
    (C : CycleComponent A S L) {i j m : Fin L} (hne : i ≠ j)
    (hblue : A (C.cyc i) (C.cyc j) = 0)
    (him : A (C.cyc i) (C.cyc m) = 1) (hmj : A (C.cyc m) (C.cyc j) = 1) :
    (extCommon A T (C.cyc i) (C.cyc j) : ℤ) ≤ deg A (C.cyc i) + deg A (C.cyc j) - 16 := by
  have hdec := common_decomp_root h hroot (C.memS i) (C.memS j)
  have hne' : C.cyc i ≠ C.cyc j := fun he => hne (C.inj he)
  have hb := blue_pair_red_common (A := A) 2 9 (C.cyc i) (C.cyc j) hne' hblue
  norm_num at hb
  have hdn := deficit_nonnegative h (C.cyc i) (C.cyc j)
  have hge1 : 1 ≤ ∑ s ∈ S, A (C.cyc i) s * A s (C.cyc j) := by
    have hs := Finset.single_le_sum (f := fun s => A (C.cyc i) s * A s (C.cyc j))
      (fun s _ => mul_nonneg (entry_nonneg h (C.cyc i) s) (entry_nonneg h s (C.cyc j)))
      (C.memS m)
    rw [him, hmj] at hs
    linarith
  omega

theorem three_bit_deficit_ineq {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T) (hS : S.card = 10)
    {L : ℕ} (C : CycleComponent A S L) (i : Fin L) :
    let u₁ := C.cyc (prevL C.hL i)
    let u₂ := C.cyc i
    let u₃ := C.cyc (nextL C.hL i)
    ((T.filter (fun t => A u₁ t = 0 ∧ A u₂ t = 0 ∧ A u₃ t = 0)).card : ℤ) +
      ((T.filter (fun t => A u₁ t = 1 ∧ A u₂ t = 1 ∧ A u₃ t = 1)).card : ℤ) ≤
      9 - deg A u₂ ∧
    (extCommon A T u₁ u₂ : ℤ) ≤ 1 ∧
    (extCommon A T u₂ u₃ : ℤ) ≤ 1 ∧
    (extCommon A T u₁ u₃ : ℤ) ≤ deg A u₁ + deg A u₃ - 16 := by
  intro u₁ u₂ u₃
  have hTcard : (T.card : ℤ) = 14 := by
    have h1 := card_T hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
    have h2 : (S.card : ℤ) = 10 := by exact_mod_cast hS
    omega
  have h12 : A u₁ u₂ = 1 := by
    rw [h.symm u₁ u₂]
    exact (C.adjS i u₁ (C.memS _)).mpr (Or.inl rfl)
  have h23 : A u₂ u₃ = 1 :=
    (C.adjS i u₃ (C.memS _)).mpr (Or.inr rfl)
  have hne13 : prevL C.hL i ≠ nextL C.hL i := prevL_ne_nextL C.hL i
  have hL7 := C.hL
  have h13_blue : A u₁ u₃ = 0 := by
    rcases h.binary u₁ u₃ with h0 | h1
    · exact h0
    · exfalso
      have hmem := (C.adjS (prevL C.hL i) u₃ (C.memS _)).mp h1
      rcases hmem with hpp | hpn
      · have hval := congrArg Fin.val (C.inj hpp)
        dsimp [prevL, nextL] at hval
        have hi := i.isLt
        split_ifs at hval <;> omega
      · rw [nextL_prevL C.hL i] at hpn
        exact nextL_ne_self C.hL i (C.inj hpn)
  have hm12 : (extCommon A T u₁ u₂ : ℤ) ≤ 1 := cycle_extCommon_adj_le h hroot C h12
  have hm23 : (extCommon A T u₂ u₃ : ℤ) ≤ 1 := cycle_extCommon_adj_le h hroot C h23
  have hm13 : (extCommon A T u₁ u₃ : ℤ) ≤ deg A u₁ + deg A u₃ - 16 :=
    cycle_extCommon_dist2_le h hroot C hne13 h13_blue h12 h23
  have hid (t : Fin 25) :
      ((1 - A u₁ t) * (1 - A u₂ t) * (1 - A u₃ t) + A u₁ t * A u₂ t * A u₃ t : ℤ) =
        1 - (A u₁ t + A u₂ t + A u₃ t) +
          (A u₁ t * A u₂ t + A u₂ t * A u₃ t + A u₁ t * A u₃ t) := by
    ring
  have hsum_id :
      (∑ t ∈ T, ((1 - A u₁ t) * (1 - A u₂ t) * (1 - A u₃ t) + A u₁ t * A u₂ t * A u₃ t)) =
        14 - (((extNbrs A T u₁).card : ℤ) + ((extNbrs A T u₂).card : ℤ) +
            ((extNbrs A T u₃).card : ℤ)) +
          ((extCommon A T u₁ u₂ : ℤ) + (extCommon A T u₂ u₃ : ℤ) +
            (extCommon A T u₁ u₃ : ℤ)) := by
    rw [Finset.sum_congr rfl (fun t _ => hid t)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hTcard]
    have hs1 : (∑ t ∈ T, A u₁ t) = ((extNbrs A T u₁).card : ℤ) :=
      sum_filter_one_eq_card T (A u₁) (fun t _ => h.binary u₁ t)
    have hs2 : (∑ t ∈ T, A u₂ t) = ((extNbrs A T u₂).card : ℤ) :=
      sum_filter_one_eq_card T (A u₂) (fun t _ => h.binary u₂ t)
    have hs3 : (∑ t ∈ T, A u₃ t) = ((extNbrs A T u₃).card : ℤ) :=
      sum_filter_one_eq_card T (A u₃) (fun t _ => h.binary u₃ t)
    have hc12 : (∑ t ∈ T, A u₁ t * A u₂ t) = (extCommon A T u₁ u₂ : ℤ) := by
      rw [extCommon_eq_sum h T u₁ u₂]
      exact Finset.sum_congr rfl (fun t _ => by rw [h.symm t u₂])
    have hc23 : (∑ t ∈ T, A u₂ t * A u₃ t) = (extCommon A T u₂ u₃ : ℤ) := by
      rw [extCommon_eq_sum h T u₂ u₃]
      exact Finset.sum_congr rfl (fun t _ => by rw [h.symm t u₃])
    have hc13 : (∑ t ∈ T, A u₁ t * A u₃ t) = (extCommon A T u₁ u₃ : ℤ) := by
      rw [extCommon_eq_sum h T u₁ u₃]
      exact Finset.sum_congr rfl (fun t _ => by rw [h.symm t u₃])
    rw [hs1, hs2, hs3, hc12, hc23, hc13]
    ring
  have h000 : (∑ t ∈ T, (1 - A u₁ t) * (1 - A u₂ t) * (1 - A u₃ t)) =
      ((T.filter (fun t => A u₁ t = 0 ∧ A u₂ t = 0 ∧ A u₃ t = 0)).card : ℤ) := by
    have hpt : ∀ t ∈ T, (1 - A u₁ t) * (1 - A u₂ t) * (1 - A u₃ t) =
        if A u₁ t = 0 ∧ A u₂ t = 0 ∧ A u₃ t = 0 then (1 : ℤ) else 0 := by
      intro t _
      rcases h.binary u₁ t with a0 | a1 <;>
        rcases h.binary u₂ t with b0 | b1 <;>
        rcases h.binary u₃ t with c0 | c1 <;>
        simp [*]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
    simp
  have h111 : (∑ t ∈ T, A u₁ t * A u₂ t * A u₃ t) =
      ((T.filter (fun t => A u₁ t = 1 ∧ A u₂ t = 1 ∧ A u₃ t = 1)).card : ℤ) := by
    have hpt : ∀ t ∈ T, A u₁ t * A u₂ t * A u₃ t =
        if A u₁ t = 1 ∧ A u₂ t = 1 ∧ A u₃ t = 1 then (1 : ℤ) else 0 := by
      intro t _
      rcases h.binary u₁ t with a0 | a1 <;>
        rcases h.binary u₂ t with b0 | b1 <;>
        rcases h.binary u₃ t with c0 | c1 <;>
        simp [*]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
    simp
  have hn1 := extNbrs_card_cycle h hroot C (prevL C.hL i)
  have hn2 := extNbrs_card_cycle h hroot C i
  have hn3 := extNbrs_card_cycle h hroot C (nextL C.hL i)
  rw [Finset.sum_add_distrib, h000, h111] at hsum_id
  dsimp only [u₁, u₂, u₃] at hsum_id h000 h111 hm12 hm23 hm13 ⊢
  refine ⟨?_, hm12, hm23, hm13⟩
  omega

theorem cycle_deg_le_nine {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T) (hS : S.card = 10)
    {L : ℕ} (C : CycleComponent A S L) (i : Fin L) :
    deg A (C.cyc i) ≤ 9 := by
  have h3 := (three_bit_deficit_ineq h hroot hS C i).1
  have hnn1 : (0 : ℤ) ≤ ((T.filter (fun t =>
      A (C.cyc (prevL C.hL i)) t = 0 ∧ A (C.cyc i) t = 0 ∧
      A (C.cyc (nextL C.hL i)) t = 0)).card : ℤ) := Int.natCast_nonneg _
  have hnn2 : (0 : ℤ) ≤ ((T.filter (fun t =>
      A (C.cyc (prevL C.hL i)) t = 1 ∧ A (C.cyc i) t = 1 ∧
      A (C.cyc (nextL C.hL i)) t = 1)).card : ℤ) := Int.natCast_nonneg _
  omega

/-! ## Extra-vertex inequalities (`S \ range C.cyc`) -/

theorem extra_extNbrs_card {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T) {x : Fin 25} (hxS : x ∈ S) :
    ((extNbrs A T x).card : ℤ) = deg A x - 1 - ∑ s ∈ S, A x s := by
  have hpart := deg_partition h hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover (u := x)
  unfold dH at hpart
  have hr : A x r = 1 := (h.symm x r).trans (hroot.red_in_S x hxS)
  have hT_symm : (∑ z ∈ T, A z x) = ∑ t ∈ T, A x t :=
    Finset.sum_congr rfl (fun t _ => h.symm t x)
  have hT_sum : (∑ t ∈ T, A x t) = ((extNbrs A T x).card : ℤ) :=
    sum_filter_one_eq_card T (A x) (fun t _ => h.binary x t)
  omega

theorem extra_cycle_common_le {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T)
    {x c : Fin 25} (hxS : x ∈ S) (hcS : c ∈ S) (hne : x ≠ c) (hblue : A x c = 0)
    (hdc9 : deg A c = 9) :
    (extCommon A T x c : ℤ) ≤ ((extNbrs A T x).card : ℤ) + (∑ s ∈ S, A x s) - 5 := by
  have hdec := common_decomp_root h hroot hxS hcS
  have hb := blue_pair_red_common (A := A) 2 9 x c hne hblue
  norm_num at hb
  have hdn := deficit_nonnegative h x c
  have hnn := sum_S_prod_nonneg h S x c
  have hx := extra_extNbrs_card h hroot hxS
  omega

theorem extra_extra_common_le {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T)
    {x y : Fin 25} (hxS : x ∈ S) (hyS : y ∈ S) (hne : x ≠ y) :
    (A x y = 1 → (extCommon A T x y : ℤ) ≤ 1) ∧
    (A x y = 0 → (extCommon A T x y : ℤ) ≤
      ((extNbrs A T x).card : ℤ) + ((extNbrs A T y).card : ℤ) +
        (∑ s ∈ S, A x s) + (∑ s ∈ S, A y s) - 13) := by
  have hdec := common_decomp_root h hroot hxS hyS
  have hnn := sum_S_prod_nonneg h S x y
  constructor
  · intro hred
    have hcap := h.red_cap x y hred
    omega
  · intro hblue
    have hb := blue_pair_red_common (A := A) 2 9 x y hne hblue
    norm_num at hb
    have hdn := deficit_nonnegative h x y
    have hx := extra_extNbrs_card h hroot hxS
    have hy := extra_extNbrs_card h hroot hyS
    omega

theorem ext_S_deg_le_six {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10) (hroot : RootedSetup A r S T)
    (hS : S.card = 10) {t : Fin 25} (htT : t ∈ T) :
    (S.filter (fun s => A s t = 1)).card ≤ 6 := by
  have hdeg_r : deg A r = 10 := by
    have hpart := sum_partition S T r hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
      (fun u => A r u)
    have hS1 : (∑ s ∈ S, A r s) = 10 := by
      rw [Finset.sum_congr rfl (fun s hs => hroot.red_in_S s hs), Finset.sum_const, nsmul_eq_mul, hS]
      norm_num
    have hT0 : (∑ t' ∈ T, A r t') = 0 := Finset.sum_eq_zero (fun t' ht' => hroot.blue_in_T t' ht')
    unfold deg
    rw [hpart, h.loopless r, hS1, hT0]
    norm_num
  have hblue : A r t = 0 := hroot.blue_in_T t htT
  have hne : r ≠ t := fun he => hroot.v_not_in_T (he ▸ htT)
  have hb := blue_pair_red_common (A := A) 2 9 r t hne hblue
  norm_num at hb
  have hdn := deficit_nonnegative h r t
  have hcap : common A r t ≤ 6 := by have := hmax t; omega
  have hsub : (∑ s ∈ S, A r s * A s t) ≤ common A r t := by
    unfold common
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun u _ _ => mul_nonneg (entry_nonneg h r u) (entry_nonneg h u t))
  have hS_eq : (∑ s ∈ S, A r s * A s t) = ((S.filter (fun s => A s t = 1)).card : ℤ) := by
    have hpt : ∀ s ∈ S, A r s * A s t = A s t := fun s hs => by
      rw [hroot.red_in_S s hs, one_mul]
    rw [Finset.sum_congr rfl hpt]
    exact sum_filter_one_eq_card S (fun s => A s t) (fun s _ => h.binary s t)
  omega

/-! ## Bridge to `WeightedEdgeCover` (n = 14, s = 10) -/

def anchorDeg10 (K M : List ℕ) (a : ℕ) : ℕ :=
  1 + bitCount 10 (K.getD a 0) + (M.filter (fun m => m.testBit a)).length

def cfg10 (K M : List ℕ) : CapConfig 14 10 where
  M := fun i => M.getD i 0
  minExtDeg := 4
  allowedDeg := fun _ d => decide (7 ≤ d ∧ d ≤ 10)
  U := fun i d a =>
    (if (M.getD i 0).testBit a then (2 : ℤ) else (d : ℤ) + (anchorDeg10 K M a : ℤ) - 14) -
      (bitCount 10 ((M.getD i 0) &&& (K.getD a 0)) : ℤ)
  K := fun i j d f e =>
    (if e then (2 : ℤ) else (d : ℤ) + (f : ℤ) - 14) -
      (bitCount 10 ((M.getD i 0) &&& (M.getD j 0)) : ℤ)

def initA10 (M : List ℕ) : List ℕ :=
  (List.range 14).map fun i =>
    (List.range 14).foldl (fun acc j =>
      if i ≠ j && decide (bitCount 10 ((M.getD i 0) &&& (M.getD j 0)) ≤ 2) then
        acc ||| (1 <<< j)
      else acc) 0

def initState10 (M : List ℕ) : State 14 where
  A := initA10 M
  F := List.replicate 14 0
  D := List.replicate 14 1920

private theorem testBit_initA10_fold (m : ℕ) (i j : ℕ) (hi : i < 14) (hj : j < 14)
    (M : List ℕ) :
    ((List.range m).foldl (fun acc j' =>
      if i ≠ j' && decide (bitCount 10 ((M.getD i 0) &&& (M.getD j' 0)) ≤ 2) then
        acc ||| (1 <<< j')
      else acc) 0).testBit j =
      (decide (j < m) && decide (i ≠ j) && decide (bitCount 10 ((M.getD i 0) &&& (M.getD j 0)) ≤ 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs with hc
      · rw [Nat.testBit_or, ih]
        by_cases hjm : j = m
        · subst hjm
          have h1 : ((1 <<< j : ℕ).testBit j) = true := by
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
            simp
          rw [h1, Bool.or_true]
          have hj_lt : j < j + 1 := Nat.lt_succ_self j
          simp only [hj_lt, decide_true, Bool.true_and]
          exact hc.symm
        · have h1 : ((1 <<< m : ℕ).testBit j) = false := by
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
            simp [Ne.symm hjm]
          rw [h1, Bool.or_false]
          have hlt : decide (j < m + 1) = decide (j < m) := by
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            omega
          rw [hlt]
      · rw [ih]
        by_cases hjm : j = m
        · subst hjm
          have hjj : decide (j < j) = false := by simp
          have hj1 : decide (j < j + 1) = true := by simp
          rw [hjj, Bool.false_and, Bool.false_and, hj1, Bool.true_and]
          exact (Bool.eq_false_iff.mpr hc).symm
        · have hlt : decide (j < m + 1) = decide (j < m) := by
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            omega
          rw [hlt]

private theorem testBit_initA10 (M : List ℕ) (i j : Fin 14) :
    ((initA10 M).getD i.val 0).testBit j.val =
      (decide (i ≠ j) && decide (bitCount 10 ((M.getD i.val 0) &&& (M.getD j.val 0)) ≤ 2)) := by
  unfold initA10
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp),
    Option.map_some, List.getElem_range, Option.getD_some]
  rw [testBit_initA10_fold 14 i.val j.val i.isLt j.isLt M]
  simp only [j.isLt, decide_true, Bool.true_and]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]

/-- Anchored configuration realization for a degree-10 rooted graph. -/
theorem realized_of_anchors {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10) (hroot : RootedSetup A r S T)
    (hS : S.card = 10) (hT : T.card = 14)
    (α : Fin 10 ≃ {u // u ∈ S}) (β : Fin 14 ≃ {z // z ∈ T})
    (K M : List ℕ)
    (hKlen : K.length = 10) (hMlen : M.length = 14)
    (hK : ∀ a b : Fin 10, (K.getD a.val 0).testBit b.val = decide (A (α a).1 (α b).1 = 1))
    (hM : ∀ (z : Fin 14) (a : Fin 10), (M.getD z.val 0).testBit a.val = decide (A (α a).1 (β z).1 = 1)) :
    Realized (cfg10 K M) (fun i => (deg A (β i).1).toNat)
      (fun i j => decide (A (β i).1 (β j).1 = 1)) ∧
    StateValid (cfg10 K M) (initState10 M) (fun i => (deg A (β i).1).toNat)
      (fun i j => decide (A (β i).1 (β j).1 = 1)) := by
  let dFun : Fin 14 → ℕ := fun i => (deg A (β i).1).toNat
  let adj : Fin 14 → Fin 14 → Bool := fun i j => decide (A (β i).1 (β j).1 = 1)
  have hd_bounds : ∀ i : Fin 14, 7 ≤ deg A (β i).1 ∧ deg A (β i).1 ≤ 10 := fun i =>
    ⟨minimum_degree_ge_seven_of_cap A h hmax (β i).1, hmax (β i).1⟩
  have hS_mem_eq : ∀ (z : Fin 14),
      bitCount 10 (M.getD z.val 0) = (∑ a : Fin 10, if A (α a).1 (β z).1 = 1 then 1 else 0) := by
    intro z
    rw [bitCount_eq_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hM z a]
    by_cases ha : A (α a).1 (β z).1 = 1 <;> simp [ha]
  have hS_sum_z : ∀ (z : Fin 14),
      (bitCount 10 (M.getD z.val 0) : ℤ) = ∑ s ∈ S, A (β z).1 s := by
    intro z
    rw [hS_mem_eq z]
    push_cast
    have hs := sum_equiv_finset S α (fun s => A (β z).1 s)
    rw [← hs]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [h.symm (β z).1 (α a).1]
    rcases h.binary (α a).1 (β z).1 <;> simp [*]
  have hExt_card : ∀ (i : Fin 14),
      (Finset.univ.filter (fun z : Fin 14 => adj i z = true)).card =
        dFun i - bitCount 10 (M.getD i.val 0) := by
    intro i
    have hpart := deg_partition h hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
      (u := (β i).1)
    unfold dH at hpart
    have hr0 : A (β i).1 r = 0 := (h.symm (β i).1 r).trans (hroot.blue_in_T (β i).1 (β i).2)
    have hT_symm : (∑ z ∈ T, A z (β i).1) = ∑ t ∈ T, A (β i).1 t :=
      Finset.sum_congr rfl (fun t _ => h.symm t (β i).1)
    have hT_eq : (∑ t ∈ T, A (β i).1 t) =
        ((Finset.univ.filter (fun z : Fin 14 => adj i z = true)).card : ℤ) := by
      have hs := sum_equiv_finset T β (fun t => A (β i).1 t)
      rw [← hs, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rcases h.binary (β i).1 (β z).1 <;> simp [adj, *]
    have hdb := hd_bounds i
    have hd_nn : (dFun i : ℤ) = deg A (β i).1 := Int.toNat_of_nonneg (by omega)
    have hSi := hS_sum_z i
    omega
  have hExt_ge : ∀ i : Fin 14, 4 ≤ dFun i - bitCount 10 (M.getD i.val 0) := by
    intro i
    have hblue : A r (β i).1 = 0 := hroot.blue_in_T (β i).1 (β i).2
    have hne : r ≠ (β i).1 := fun he => hroot.v_not_in_T (he ▸ (β i).2)
    have hdeg_r : deg A r = 10 := by
      have hp := sum_partition S T r hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
        (fun u => A r u)
      have hS1 : (∑ s ∈ S, A r s) = 10 := by
        rw [Finset.sum_congr rfl (fun s hs => hroot.red_in_S s hs), Finset.sum_const, nsmul_eq_mul, hS]
        norm_num
      have hT0 : (∑ t ∈ T, A r t) = 0 := Finset.sum_eq_zero (fun t ht => hroot.blue_in_T t ht)
      unfold deg
      rw [hp, h.loopless r, hS1, hT0]
      norm_num
    have hb := blue_pair_red_common (A := A) 2 9 r (β i).1 hne hblue
    norm_num at hb
    rw [hdeg_r] at hb
    have hdn := deficit_nonnegative h r (β i).1
    have hle : (∑ s ∈ S, A (β i).1 s) ≤ common A r (β i).1 := by
      have hsub : (∑ s ∈ S, A r s * A s (β i).1) ≤ common A r (β i).1 := by
        unfold common
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun u _ _ => mul_nonneg (entry_nonneg h r u) (entry_nonneg h u (β i).1))
      refine le_trans (le_of_eq ?_) hsub
      refine Finset.sum_congr rfl (fun s hs => ?_)
      rw [hroot.red_in_S s hs, one_mul, h.symm (β i).1 s]
    have hSi := hS_sum_z i
    have hdb := hd_bounds i
    have hd_nn : (dFun i : ℤ) = deg A (β i).1 := Int.toNat_of_nonneg (by omega)
    omega
  have hS_inter_M_K : ∀ (i : Fin 14) (a : Fin 10),
      (bitCount 10 ((M.getD i.val 0) &&& (K.getD a.val 0)) : ℤ) =
        ∑ s ∈ S, A (α a).1 s * A s (β i).1 := by
    intro i a
    rw [bitCount_eq_sum]
    push_cast
    have hs := sum_equiv_finset S α (fun s => A (α a).1 s * A s (β i).1)
    rw [← hs]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Nat.testBit_and, hM i b, hK a b]
    rcases h.binary (α a).1 (α b).1 <;> rcases h.binary (α b).1 (β i).1 <;> simp [*]
  have hS_inter_M_M : ∀ (i j : Fin 14),
      (bitCount 10 ((M.getD i.val 0) &&& (M.getD j.val 0)) : ℤ) =
        ∑ s ∈ S, A (β i).1 s * A s (β j).1 := by
    intro i j
    rw [bitCount_eq_sum]
    push_cast
    have hs := sum_equiv_finset S α (fun s => A (β i).1 s * A s (β j).1)
    rw [← hs]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Nat.testBit_and, hM i a, hM j a, h.symm (β i).1 (α a).1]
    rcases h.binary (α a).1 (β i).1 <;> rcases h.binary (α a).1 (β j).1 <;> simp [*]
  have hAnchor_deg : ∀ a : Fin 10, (anchorDeg10 K M a.val : ℤ) = deg A (α a).1 := by
    intro a
    have hp := deg_partition h hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
      (u := (α a).1)
    unfold dH at hp
    have hr1 : A (α a).1 r = 1 := (h.symm (α a).1 r).trans (hroot.red_in_S _ (α a).2)
    have hT_symm : (∑ z ∈ T, A z (α a).1) = ∑ t ∈ T, A (α a).1 t :=
      Finset.sum_congr rfl (fun t _ => h.symm t (α a).1)
    have hK_eq : (bitCount 10 (K.getD a.val 0) : ℤ) = ∑ s ∈ S, A (α a).1 s := by
      rw [bitCount_eq_sum]
      push_cast
      have hs := sum_equiv_finset S α (fun s => A (α a).1 s)
      rw [← hs]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hK a b]
      rcases h.binary (α a).1 (α b).1 <;> simp [*]
    have hM_eq : ((M.filter (fun m => m.testBit a.val)).length : ℤ) = ∑ t ∈ T, A (α a).1 t := by
      have hs := sum_equiv_finset T β (fun t => A (α a).1 t)
      rw [← hs]
      have hfilt : ((Finset.univ : Finset (Fin 14)).filter (fun z => (M.getD z.val 0).testBit a.val = true)).card =
          (M.filter (fun m => m.testBit a.val)).length := by
        have hsum_range : (M.filter (fun m => m.testBit a.val)).length =
            ((List.finRange 14).filter (fun z : Fin 14 => (M.getD z.val 0).testBit a.val)).length := by
          have hMeq : M = (List.finRange 14).map (fun z : Fin 14 => M.getD z.val 0) := by
            apply List.ext_getElem (by simp [hMlen])
            intro i hi1 hi2
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < M.length)]
          conv_lhs => rw [hMeq, List.filter_map, List.length_map]
          rfl
        rw [hsum_range, ← List.toFinset_card_of_nodup ((List.nodup_finRange 14).filter _)]
        congr 1
        ext z
        simp
      have hcard' : (∑ z : Fin 14, A (α a).1 (β z).1) =
          ((Finset.univ.filter (fun z : Fin 14 => (M.getD z.val 0).testBit a.val = true)).card : ℤ) := by
        have hterm : ∀ z : Fin 14, A (α a).1 (β z).1 =
            if (M.getD z.val 0).testBit a.val = true then (1 : ℤ) else 0 := by
          intro z
          rw [hM z a]
          rcases h.binary (α a).1 (β z).1 <;> simp [*]
        rw [Finset.sum_congr rfl (fun z _ => hterm z), ← Finset.sum_filter]
        simp
      rw [hfilt] at hcard'
      exact hcard'.symm
    unfold anchorDeg10
    push_cast
    omega
  have hR : Realized (cfg10 K M) dFun adj := by
    refine ⟨?_, ?_, ?_, ?_, hExt_ge, hExt_card, ?_, ?_⟩
    · intro i j
      simp [adj, h.symm (β i).1 (β j).1]
    · intro i
      simp [adj, h.loopless (β i).1]
    · intro i
      have hdb := hd_bounds i
      simp [cfg10, dFun]
      omega
    · intro i
      dsimp only [cfg10]
      have := hExt_ge i
      omega
    · intro i a
      rw [Finset.card_filter]
      push_cast
      have hpart := sum_partition S T r hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
        (fun u => A (β i).1 u * A u (α a).1)
      have hr0 : A (β i).1 r * A r (α a).1 = 0 := by
        rw [(h.symm (β i).1 r).trans (hroot.blue_in_T (β i).1 (β i).2), zero_mul]
      have hS_term : (∑ s ∈ S, A (β i).1 s * A s (α a).1) =
          (bitCount 10 ((M.getD i.val 0) &&& (K.getD a.val 0)) : ℤ) := by
        rw [hS_inter_M_K i a]
        exact Finset.sum_congr rfl (fun s _ => by rw [h.symm (β i).1 s, h.symm s (α a).1, mul_comm])
      have hT_term : (∑ t ∈ T, A (β i).1 t * A t (α a).1) =
          ∑ z : Fin 14, if adj i z = true ∧ ((cfg10 K M).M z.val).testBit a.val = true then (1 : ℤ) else 0 := by
        have hs := sum_equiv_finset T β (fun t => A (β i).1 t * A t (α a).1)
        rw [← hs]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        have hMz : ((cfg10 K M).M z.val).testBit a.val = decide (A (α a).1 (β z).1 = 1) := hM z a
        rw [h.symm (β z).1 (α a).1]
        rcases h.binary (β i).1 (β z).1 with hb0 | hb1 <;>
          rcases h.binary (α a).1 (β z).1 with hk0 | hk1 <;>
          simp [adj, hMz, *]
      have hcomm : common A (β i).1 (α a).1 =
          (bitCount 10 ((M.getD i.val 0) &&& (K.getD a.val 0)) : ℤ) +
          ∑ z : Fin 14, if adj i z = true ∧ ((cfg10 K M).M z.val).testBit a.val = true then (1 : ℤ) else 0 := by
        unfold common
        rw [hpart, hr0, hS_term, hT_term]
        ring
      have hsum_eq : (∑ z : Fin 14, if adj i z = true ∧ ((cfg10 K M).M z.val).testBit a.val = true then (1 : ℤ) else 0) =
          common A (β i).1 (α a).1 - (bitCount 10 ((M.getD i.val 0) &&& (K.getD a.val 0)) : ℤ) := by
        omega
      rw [hsum_eq]
      have hne_ia : (β i).1 ≠ (α a).1 := fun he => hroot.v_not_in_T (by
        have hmem := (α a).2
        have hdis := Finset.disjoint_left.mp hroot.disjoint hmem
        exact False.elim (hdis (he ▸ (β i).2)))
      have hdb := hd_bounds i
      have hd_nn : (dFun i : ℤ) = deg A (β i).1 := Int.toNat_of_nonneg (by omega)
      have ha_deg := hAnchor_deg a
      dsimp only [cfg10]
      rcases h.binary (β i).1 (α a).1 with h0 | h1
      · have hnot : (M.getD i.val 0).testBit a.val = false := by
          rw [hM i a, h.symm (α a).1 (β i).1]
          simp [h0]
        have hb := blue_pair_red_common (A := A) 2 9 (β i).1 (α a).1 hne_ia h0
        norm_num at hb
        have hdn := deficit_nonnegative h (β i).1 (α a).1
        simp only [hnot, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hyes : (M.getD i.val 0).testBit a.val = true := by
          rw [hM i a, h.symm (α a).1 (β i).1]
          simp [h1]
        have hr_cap := h.red_cap (β i).1 (α a).1 h1
        simp only [hyes, ↓reduceIte]
        omega
    · intro i j hij
      rw [Finset.card_filter]
      push_cast
      have hpart := sum_partition S T r hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
        (fun u => A (β i).1 u * A u (β j).1)
      have hr0 : A (β i).1 r * A r (β j).1 = 0 := by
        rw [(h.symm (β i).1 r).trans (hroot.blue_in_T (β i).1 (β i).2), zero_mul]
      have hT_term : (∑ t ∈ T, A (β i).1 t * A t (β j).1) =
          ∑ z : Fin 14, if adj i z = true ∧ adj j z = true then (1 : ℤ) else 0 := by
        have hs := sum_equiv_finset T β (fun t => A (β i).1 t * A t (β j).1)
        rw [← hs]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [h.symm (β z).1 (β j).1]
        rcases h.binary (β i).1 (β z).1 <;>
          rcases h.binary (β j).1 (β z).1 <;>
          simp [adj, *]
      have hcomm : common A (β i).1 (β j).1 =
          (bitCount 10 ((M.getD i.val 0) &&& (M.getD j.val 0)) : ℤ) +
          ∑ z : Fin 14, if adj i z = true ∧ adj j z = true then (1 : ℤ) else 0 := by
        unfold common
        rw [hpart, hr0, hS_inter_M_M i j, hT_term]
        ring
      have hne_ij : (β i).1 ≠ (β j).1 := fun he => hij (β.injective (Subtype.ext he))
      have hdi := hd_bounds i
      have hdj := hd_bounds j
      have hd_nni : (dFun i : ℤ) = deg A (β i).1 := Int.toNat_of_nonneg (by omega)
      have hd_nnj : (dFun j : ℤ) = deg A (β j).1 := Int.toNat_of_nonneg (by omega)
      dsimp only [cfg10] at hcomm ⊢
      rcases h.binary (β i).1 (β j).1 with h0 | h1
      · have hnot : adj i j = false := by simp [adj, h0]
        have hb := blue_pair_red_common (A := A) 2 9 (β i).1 (β j).1 hne_ij h0
        norm_num at hb
        have hdn := deficit_nonnegative h (β i).1 (β j).1
        simp only [hnot, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hyes : adj i j = true := by simp [adj, h1]
        have hcap := h.red_cap (β i).1 (β j).1 h1
        simp only [hyes, ↓reduceIte]
        omega
  have hV : StateValid (cfg10 K M) (initState10 M) dFun adj := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [initState10, initA10]
    · simp [initState10]
    · simp [initState10]
    · intro i
      have hget : (initState10 M).D.getD i.val 0 = 1920 := by
        simp only [initState10, List.getD_eq_getElem?_getD, List.getElem?_replicate,
          i.isLt, ↓reduceIte, Option.getD_some]
      rw [hget]
      have hdb := hd_bounds i
      have hdin : dFun i = 7 ∨ dFun i = 8 ∨ dFun i = 9 ∨ dFun i = 10 := by
        dsimp [dFun]; omega
      rcases hdin with h7 | h8 | h9 | h10
      · rw [h7]; decide
      · rw [h8]; decide
      · rw [h9]; decide
      · rw [h10]; decide
    · intro i j hij
      dsimp only [initState10]
      rw [testBit_initA10 M i j, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      have hij' : i ≠ j := by
        intro he
        subst he
        simp [adj, h.loopless (β i).1] at hij
      refine ⟨hij', ?_⟩
      have hadj1 : A (β i).1 (β j).1 = 1 := by
        simpa [adj] using hij
      have hcap := h.red_cap (β i).1 (β j).1 hadj1
      have hpart := sum_partition S T r hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
        (fun u => A (β i).1 u * A u (β j).1)
      have hr0 : A (β i).1 r * A r (β j).1 = 0 := by
        rw [(h.symm (β i).1 r).trans (hroot.blue_in_T (β i).1 (β i).2), zero_mul]
      have hT_nn : 0 ≤ ∑ t ∈ T, A (β i).1 t * A t (β j).1 :=
        Finset.sum_nonneg (fun t _ => mul_nonneg (entry_nonneg h _ t) (entry_nonneg h t _))
      have hcomm : common A (β i).1 (β j).1 =
          (bitCount 10 ((M.getD i.val 0) &&& (M.getD j.val 0)) : ℤ) +
          ∑ t ∈ T, A (β i).1 t * A t (β j).1 := by
        unfold common
        rw [hpart, hr0, hS_inter_M_M i j]
        ring
      omega
    · intro i j hF
      have hget0 : (initState10 M).F.getD i.val 0 = 0 := by
        simp only [initState10, List.getD_eq_getElem?_getD, List.getElem?_replicate,
          i.isLt, ↓reduceIte, Option.getD_some]
      rw [hget0, Nat.zero_testBit] at hF
      cases hF
  exact ⟨hR, hV⟩

theorem exclude_of_deg10_cert {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10) (hroot : RootedSetup A r S T)
    (hS : S.card = 10) (hT : T.card = 14)
    (α : Fin 10 ≃ {u // u ∈ S}) (β : Fin 14 ≃ {z // z ∈ T})
    (K M : List ℕ) (hKlen : K.length = 10) (hMlen : M.length = 14)
    (hK : ∀ a b : Fin 10, (K.getD a.val 0).testBit b.val = decide (A (α a).1 (α b).1 = 1))
    (hM : ∀ (z : Fin 14) (a : Fin 10), (M.getD z.val 0).testBit a.val = decide (A (α a).1 (β z).1 = 1))
    (cert : CertTree)
    (hchk : checkCert (cfg10 K M) 10 (initState10 M) cert = true) : False := by
  obtain ⟨hR, hV⟩ := realized_of_anchors h hmax hroot hS hT α β K M hKlen hMlen hK hM
  exact checkCert_sound (cfg10 K M) 10 (initState10 M) cert hchk
    (fun i => (deg A (β i).1).toNat) (fun i j => decide (A (β i).1 (β j).1 = 1))
    (fun i => by have := hmax (β i).1; omega) hR hV

#print axioms three_bit_deficit_ineq
#print axioms cycle_deg_le_nine
#print axioms extra_cycle_common_le
#print axioms extra_extra_common_le
#print axioms ext_S_deg_le_six
#print axioms realized_of_anchors
#print axioms exclude_of_deg10_cert

end LeapsInBounds.Proofs.BookRamseyDegreeTenCycles
