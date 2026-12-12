module

public import LeapsInBounds.Proofs.BookRamseyDegreeTenPaths
public import LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover
public import LeapsInBounds.Proofs.Deg10CycleCover.L7
public import LeapsInBounds.Proofs.Deg10CycleCover.L8
public import LeapsInBounds.Proofs.Deg10CycleCover.L9
public import LeapsInBounds.Proofs.Deg10CycleCover.L10
public import LeapsInBounds.Proofs.Deg10ExtraCover.G14
public import LeapsInBounds.Proofs.Deg10ExtraCover.G15
public import LeapsInBounds.Proofs.Deg10ExtraCover.G16
public import LeapsInBounds.Proofs.Deg10ExtraCover.G17
public import LeapsInBounds.Proofs.Deg10ExtraCover.G18
public import LeapsInBounds.Proofs.Deg10Certs.All

@[expose] public section

/-!
# Degree-10 Six-Long-Cycle Cover Elimination

Closes all six surviving long-cycle root profiles of degree 10
(`C₁₀`, `P₁+C₉`, `P₂+C₈`, `2P₁+C₈`, `P₁+P₂+C₇`, `3P₁+C₇`):

* `C₁₀` is closed directly by `exclude_of_cycleCerts` + `Deg10CycleCover.L10.all_certified`.
* The five shorter-cycle profiles (`L ∈ {7, 8, 9}`) are aligned to `targetMasks L`
  via `forced_target_of_cycleCerts` + `Deg10CycleCover.L{7,8,9}.all_certified`,
  sorted on equal-adjacency extra components, matched against `Deg10ExtraCover.G{14..18}.cover`,
  and closed via `Deg10Certs.exclude_of_all_mem` + `Deg10Certs.exclude_long_entry`.
-/

namespace LeapsInBounds.Proofs.BookRamseyDegreeTenCover

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyPaperCounts
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyProfileTransport
open LeapsInBounds.Proofs.BookRamseyMinSeven
open LeapsInBounds.Proofs.BookRamseyDegreeTenPaths
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycles
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover
open LeapsInBounds.Proofs.Deg10ExtraCover
open LeapsInBounds.Proofs.Deg10Certs

/-! ## Root neighborhood setup and inverse labeling -/

private theorem rootedSetup_of_deg_ten {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10) {r : Fin 25} (hr : deg A r = 10) :
    RootedSetup A r (redNeighbors A r) (Finset.univ \ insert r (redNeighbors A r)) ∧
      (redNeighbors A r).card = 10 ∧
      (Finset.univ \ insert r (redNeighbors A r)).card = 14 := by
  let S := redNeighbors A r
  let T := Finset.univ \ insert r S
  have hScard : S.card = 10 := by
    have hc := card_redNeighbors h r
    dsimp [S]
    omega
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
  have hTcard : T.card = 14 := by
    have h1 := card_T hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
    have h2 : (S.card : ℤ) = 10 := by exact_mod_cast hScard
    omega
  exact ⟨hroot, hScard, hTcard⟩

private noncomputable def equivOfLabeling {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    {cs : List Comp} {φ : Fin 25 → Fin 10} (hL : ProfileLabeling A S 10 cs φ) :
    Fin 10 ≃ {u // u ∈ S} where
  toFun y := ⟨Classical.choose (hL.surj y), (Classical.choose_spec (hL.surj y)).1⟩
  invFun u := φ u.1
  left_inv y := (Classical.choose_spec (hL.surj y)).2
  right_inv u := Subtype.ext (hL.inj _ (Classical.choose_spec (hL.surj (φ u.1))).1 u.1 u.2
    (Classical.choose_spec (hL.surj (φ u.1))).2)

private theorem adj_equivOfLabeling {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    {cs : List Comp} {φ : Fin 25 → Fin 10} (hL : ProfileLabeling A S 10 cs φ)
    (a b : Fin 10) :
    A (equivOfLabeling hL a).1 (equivOfLabeling hL b).1 = canonAdj 10 cs a b := by
  have ha := (Classical.choose_spec (hL.surj a)).2
  have hb := (Classical.choose_spec (hL.surj b)).2
  rw [hL.adj _ (equivOfLabeling hL a).2 _ (equivOfLabeling hL b).2]
  simp only [equivOfLabeling, Equiv.coe_fn_mk, ha, hb]

private theorem sum_equiv_finset {n : ℕ} (S : Finset (Fin 25)) (ψ : Fin n ≃ {u // u ∈ S})
    (f : Fin 25 → ℤ) : (∑ a : Fin n, f (ψ a).1) = ∑ s ∈ S, f s :=
  Finset.sum_bij (fun a _ => (ψ a).1) (fun a _ => (ψ a).2)
    (fun a₁ _ a₂ _ he => ψ.injective (Subtype.ext he))
    (fun s hs => ⟨ψ.symm ⟨s, hs⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ => rfl)

/-! ## Cycle component extraction -/

private def canonCycleOK (L : ℕ) (hL : 7 ≤ L) (hL10 : L ≤ 10) (cs : List Comp) : Bool :=
  (List.finRange L).all fun i =>
    (List.finRange 10).all fun b =>
      let c : Fin 10 := ⟨(10 - L) + i.val, by omega⟩
      let p : Fin 10 := ⟨(10 - L) + (prevL hL i).val, by have := (prevL hL i).isLt; omega⟩
      let n : Fin 10 := ⟨(10 - L) + (nextL hL i).val, by have := (nextL hL i).isLt; omega⟩
      decide (canonAdj 10 cs c b = 1) == (decide (b = p) || decide (b = n))

private noncomputable def cycleComponentOfLabeling {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    {cs : List Comp} {φ : Fin 25 → Fin 10} (hL : ProfileLabeling A S 10 cs φ)
    (L : ℕ) (hL7 : 7 ≤ L) (hL10 : L ≤ 10)
    (hok : canonCycleOK L hL7 hL10 cs = true) : CycleComponent A S L where
  hL := hL7
  cyc i := (equivOfLabeling hL ⟨(10 - L) + i.val, by omega⟩).1
  memS i := (equivOfLabeling hL ⟨(10 - L) + i.val, by omega⟩).2
  inj i j hij := by
    have heq := (equivOfLabeling hL).injective (Subtype.ext hij)
    have hv := congrArg Fin.val heq
    dsimp only at hv
    exact Fin.ext (by omega)
  adjS i u hu := by
    let ψ := equivOfLabeling hL
    let b := ψ.symm ⟨u, hu⟩
    have hψb : (ψ b).1 = u := congrArg Subtype.val (ψ.apply_symm_apply ⟨u, hu⟩)
    have hA : A (ψ ⟨(10 - L) + i.val, by omega⟩).1 u =
        canonAdj 10 cs ⟨(10 - L) + i.val, by omega⟩ b :=
      (congrArg (A (ψ ⟨(10 - L) + i.val, by omega⟩).1) hψb.symm).trans (adj_equivOfLabeling hL _ b)
    rw [hA]
    unfold canonCycleOK at hok
    rw [List.all_eq_true] at hok
    have hi := List.all_eq_true.mp (hok i (List.mem_finRange i)) b (List.mem_finRange b)
    have hi_iff : canonAdj 10 cs ⟨(10 - L) + i.val, by omega⟩ b = 1 ↔
        b = ⟨(10 - L) + (prevL hL7 i).val, by have := (prevL hL7 i).isLt; omega⟩ ∨
        b = ⟨(10 - L) + (nextL hL7 i).val, by have := (nextL hL7 i).isLt; omega⟩ := by
      rw [beq_iff_eq] at hi
      simpa [Bool.or_eq_true, decide_eq_true_eq] using congrArg (· = true) hi
    rw [hi_iff]
    constructor
    · rintro (hb | hb)
      · left; rw [← hψb, hb]
      · right; rw [← hψb, hb]
    · rintro (rfl | rfl)
      · left; exact ψ.symm_apply_apply _
      · right; exact ψ.symm_apply_apply _

/-! ## 14-bit bit-sum & external-mask arithmetic -/

private theorem sum_range14_lt {f : ℕ → Bool} :
    (∑ i ∈ Finset.range 14, if f i then pow2_14 i else 0) < 2 ^ 14 := by
  have h1 : (∑ i ∈ Finset.range 14, if f i then pow2_14 i else 0) ≤
      ∑ i ∈ Finset.range 14, pow2_14 i :=
    Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
  have h2 : (∑ i ∈ Finset.range 14, pow2_14 i) = 16383 := by decide
  omega

private theorem sum_range_pow2_lt (f : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

private theorem testBit_sum_range_pow2 (f : ℕ → Bool) (n k : ℕ) :
    (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0).testBit k =
      if k < n then f k else false := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    set s := ∑ i ∈ Finset.range n, if f i then 2 ^ i else 0
    have hs : s < 2 ^ n := sum_range_pow2_lt f n
    by_cases hkn : k < n
    · have hkn1 : k < n + 1 := by omega
      rw [if_pos hkn1]
      have hdvd : 2 ^ (k + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 hkn
      rcases hdvd with ⟨q, hq⟩
      by_cases hfn : f n = true
      · rw [if_pos hfn, hq, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
        have hmul : s + 2 ^ (k + 1) * q = s + 2 ^ k * (2 * q) := by rw [pow_succ]; ring
        rw [hmul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left]
        have := ih k
        rw [if_pos hkn, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at this
        exact this
      · simp only [Bool.eq_false_iff.mpr hfn, Bool.false_eq_true, ↓reduceIte, add_zero]
        simpa [hkn] using ih k
    · by_cases heq : k = n
      · subst heq
        have hlt1 : k < k + 1 := Nat.lt_succ_self k
        rw [if_pos hlt1]
        by_cases hfn : f k = true
        · rw [if_pos hfn, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
          have hdiv : (s + 2 ^ k) / 2 ^ k = 1 := by
            rw [Nat.add_div_right _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hs, zero_add]
          rw [hdiv]
          simp [hfn]
        · have hfn' : f k = false := Bool.eq_false_iff.mpr hfn
          simp only [hfn', Bool.false_eq_true, ↓reduceIte, add_zero]
          have hf := Nat.div_eq_of_lt hs
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hf]
      · have hngt : ¬(k < n + 1) := by omega
        rw [if_neg hngt]
        have hle : n + 1 ≤ k := by omega
        have htot : s + (if f n = true then 2 ^ n else 0) < 2 ^ k := by
          have hp : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
          rw [pow_succ] at hp
          split_ifs <;> omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt htot]

def extMask (A : Fin 25 → Fin 25 → ℤ) {T : Finset (Fin 25)}
    (β : Fin 14 ≃ {z // z ∈ T}) (x : Fin 25) : ℕ :=
  ∑ z : Fin 14, if A x (β z).1 = 1 then pow2_14 z.val else 0

private theorem extMask_eq_range (A : Fin 25 → Fin 25 → ℤ) {T : Finset (Fin 25)}
    (β : Fin 14 ≃ {z // z ∈ T}) (x : Fin 25) :
    extMask A β x = ∑ i ∈ Finset.range 14,
      if h : i < 14 then (if decide (A x (β ⟨i, h⟩).1 = 1) then 2 ^ i else 0) else 0 := by
  unfold extMask
  rw [Finset.sum_congr rfl (fun z _ =>
    show (if A x (β z).1 = 1 then pow2_14 z.val else 0) =
        (if h : z.val < 14 then (if decide (A x (β ⟨z.val, h⟩).1 = 1) then 2 ^ z.val else 0) else 0) by
      simp [z.isLt, pow2_14_eq])]
  exact Fin.sum_univ_eq_sum_range (fun i =>
    if h : i < 14 then (if decide (A x (β ⟨i, h⟩).1 = 1) then 2 ^ i else 0) else 0) 14

private theorem extMask_lt (A : Fin 25 → Fin 25 → ℤ) {T : Finset (Fin 25)}
    (β : Fin 14 ≃ {z // z ∈ T}) (x : Fin 25) : extMask A β x < 2 ^ 14 := by
  rw [extMask_eq_range]
  have h1 : (∑ i ∈ Finset.range 14,
      if h : i < 14 then (if decide (A x (β ⟨i, h⟩).1 = 1) then 2 ^ i else 0) else 0) ≤
      ∑ i ∈ Finset.range 14, pow2_14 i :=
    Finset.sum_le_sum (fun i hi => by
      have hi14 : i < 14 := Finset.mem_range.mp hi
      rw [pow2_14_eq]
      simp only [hi14, ↓reduceDIte]
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _)
  have h2 : (∑ i ∈ Finset.range 14, pow2_14 i) = 16383 := by decide
  omega

private theorem testBit_extMask (A : Fin 25 → Fin 25 → ℤ) {T : Finset (Fin 25)}
    (β : Fin 14 ≃ {z // z ∈ T}) (x : Fin 25) (z : Fin 14) :
    (extMask A β x).testBit z.val = decide (A x (β z).1 = 1) := by
  rw [extMask_eq_range]
  let f : ℕ → Bool := fun i => if h : i < 14 then decide (A x (β ⟨i, h⟩).1 = 1) else false
  have hcongr : (∑ i ∈ Finset.range 14,
      if h : i < 14 then (if decide (A x (β ⟨i, h⟩).1 = 1) then 2 ^ i else 0) else 0) =
      ∑ i ∈ Finset.range 14, if f i then 2 ^ i else 0 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi14 : i < 14 := Finset.mem_range.mp hi
    simp [f, hi14]
  rw [hcongr, testBit_sum_range_pow2 f 14 z.val, if_pos z.isLt]
  simp [f, z.isLt]

private theorem fastBit14_extMask (A : Fin 25 → Fin 25 → ℤ) {T : Finset (Fin 25)}
    (β : Fin 14 ≃ {z // z ∈ T}) (x : Fin 25) (z : Fin 14) :
    fastBit14 (extMask A β x) z.val = decide (A x (β z).1 = 1) := by
  rw [fastBit14_eq_testBit, testBit_extMask]

private theorem bitCount14_extMask (A : Fin 25 → Fin 25 → ℤ) {T : Finset (Fin 25)}
    (β : Fin 14 ≃ {z // z ∈ T}) (x : Fin 25) :
    bitCount14 (extMask A β x) = (extNbrs A T x).card := by
  unfold bitCount14 extNbrs
  rw [← Fin.sum_univ_eq_sum_range (fun i => if fastBit14 (extMask A β x) i then 1 else 0)]
  have hcongr : (∑ z : Fin 14, if fastBit14 (extMask A β x) z.val then 1 else 0) =
      ∑ z : Fin 14, if A x (β z).1 = 1 then 1 else 0 :=
    Finset.sum_congr rfl (fun z _ => by simp [fastBit14_extMask])
  rw [hcongr]
  have hbij : (∑ z : Fin 14, if A x (β z).1 = 1 then 1 else 0) =
      ∑ t ∈ T, if A x t = 1 then 1 else 0 :=
    Finset.sum_bij (fun z _ => (β z).1) (fun z _ => (β z).2)
      (fun z₁ _ z₂ _ he => β.injective (Subtype.ext he))
      (fun t ht => ⟨β.symm ⟨t, ht⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ => rfl)
  rw [hbij, ← Finset.sum_filter]
  simp

private theorem interCount14_extMask (A : Fin 25 → Fin 25 → ℤ) {T : Finset (Fin 25)}
    (β : Fin 14 ≃ {z // z ∈ T}) (x y : Fin 25) :
    interCount14 (extMask A β x) (extMask A β y) = extCommon A T x y := by
  unfold interCount14 extCommon extNbrs
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => if fastBit14 (extMask A β x) i && fastBit14 (extMask A β y) i then 1 else 0)]
  have hcongr : (∑ z : Fin 14,
      if fastBit14 (extMask A β x) z.val && fastBit14 (extMask A β y) z.val then 1 else 0) =
      ∑ z : Fin 14, if A x (β z).1 = 1 ∧ A y (β z).1 = 1 then 1 else 0 :=
    Finset.sum_congr rfl (fun z _ => by simp [fastBit14_extMask])
  rw [hcongr]
  have hbij : (∑ z : Fin 14, if A x (β z).1 = 1 ∧ A y (β z).1 = 1 then 1 else 0) =
      ∑ t ∈ T, if A x t = 1 ∧ A y t = 1 then 1 else 0 :=
    Finset.sum_bij (fun z _ => (β z).1) (fun z _ => (β z).2)
      (fun z₁ _ z₂ _ he => β.injective (Subtype.ext he))
      (fun t ht => ⟨β.symm ⟨t, ht⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ => rfl)
  rw [hbij, ← Finset.sum_filter]
  have hf : T.filter (fun t => A x t = 1 ∧ A y t = 1) =
      T.filter (fun t => A x t = 1) ∩ T.filter (fun t => A y t = 1) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨ht, h1, h2⟩ => ⟨⟨ht, h1⟩, ⟨ht, h2⟩⟩, fun ⟨⟨ht, h1⟩, ⟨_, h2⟩⟩ => ⟨ht, h1, h2⟩⟩
  rw [hf]
  exact (Finset.card_eq_sum_ones _).symm

private theorem interCount14_extMask_col (A : Fin 25 → Fin 25 → ℤ) {S T : Finset (Fin 25)}
    {L : ℕ} (hL : L ∈ ([7, 8, 9] : List ℕ)) (C' : CycleComponent A S L)
    (β : Fin 14 ≃ {z // z ∈ T})
    (hmask : ∀ z : Fin 14, maskOf C' (β z).1 = (targetMasks L).getD z.val 0)
    (x : Fin 25) (s : Fin L) :
    interCount14 (extMask A β x) ((colsList L).getD s.val 0) = extCommon A T x (C'.cyc s) := by
  unfold interCount14 extCommon extNbrs
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => if fastBit14 (extMask A β x) i && fastBit14 ((colsList L).getD s.val 0) i then 1 else 0)]
  have hbit_col : ∀ z : Fin 14,
      fastBit14 ((colsList L).getD s.val 0) z.val = decide (A (C'.cyc s) (β z).1 = 1) := by
    intro z
    rw [colsList_bit hL s.isLt z.isLt, ← hmask z, fastBit14_eq_testBit, testBit_maskOf C' _ s.isLt]
  have hcongr : (∑ z : Fin 14,
      if fastBit14 (extMask A β x) z.val && fastBit14 ((colsList L).getD s.val 0) z.val then 1 else 0) =
      ∑ z : Fin 14, if A x (β z).1 = 1 ∧ A (C'.cyc s) (β z).1 = 1 then 1 else 0 :=
    Finset.sum_congr rfl (fun z _ => by
      simp only [Bool.and_eq_true, fastBit14_extMask, hbit_col, decide_eq_true_eq])
  rw [hcongr]
  have hbij : (∑ z : Fin 14, if A x (β z).1 = 1 ∧ A (C'.cyc s) (β z).1 = 1 then 1 else 0) =
      ∑ t ∈ T, if A x t = 1 ∧ A (C'.cyc s) t = 1 then 1 else 0 :=
    Finset.sum_bij (fun z _ => (β z).1) (fun z _ => (β z).2)
      (fun z₁ _ z₂ _ he => β.injective (Subtype.ext he))
      (fun t ht => ⟨β.symm ⟨t, ht⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ => rfl)
  rw [hbij, ← Finset.sum_filter]
  have hf : T.filter (fun t => A x t = 1 ∧ A (C'.cyc s) t = 1) =
      T.filter (fun t => A x t = 1) ∩ T.filter (fun t => A (C'.cyc s) t = 1) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨ht, h1, h2⟩ => ⟨⟨ht, h1⟩, ⟨ht, h2⟩⟩, fun ⟨⟨ht, h1⟩, ⟨_, h2⟩⟩ => ⟨ht, h1, h2⟩⟩
  rw [hf]
  exact (Finset.card_eq_sum_ones _).symm

/-! ## Disjointness and S-partition between `C'` and low-degree extra vertices -/

private theorem two_le_sum_S_cycle {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {L : ℕ}
    (h : Avoiding 2 9 A) (C' : CycleComponent A S L) (i : Fin L) :
    (2 : ℤ) ≤ ∑ s ∈ S, A (C'.cyc i) s := by
  let p := C'.cyc (prevL C'.hL i)
  let n := C'.cyc (nextL C'.hL i)
  have hpS : p ∈ S := C'.memS _
  have hnS : n ∈ S := C'.memS _
  have hne : p ≠ n := fun he => prevL_ne_nextL C'.hL i (C'.inj he)
  have hp1 : A (C'.cyc i) p = 1 := (C'.adjS i p hpS).mpr (Or.inl rfl)
  have hn1 : A (C'.cyc i) n = 1 := (C'.adjS i n hnS).mpr (Or.inr rfl)
  have hsub : {p, n} ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => entry_nonneg h (C'.cyc i) s)
  rw [Finset.sum_pair hne, hp1, hn1] at hle
  omega

private theorem extra_disjoint_cycle {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {L : ℕ}
    (h : Avoiding 2 9 A) (C' : CycleComponent A S L)
    {x : Fin 25} (hxS : x ∈ S) (hsum : (∑ s ∈ S, A x s) ≤ 1) (i : Fin L) :
    x ≠ C'.cyc i ∧ A x (C'.cyc i) = 0 := by
  have hne : x ≠ C'.cyc i := by
    rintro rfl
    have h2 := two_le_sum_S_cycle h C' i
    omega
  have hnot : A (C'.cyc i) x ≠ 1 := by
    intro h1
    rcases (C'.adjS i x hxS).mp h1 with rfl | rfl
    · have h2 := two_le_sum_S_cycle h C' (prevL C'.hL i); omega
    · have h2 := two_le_sum_S_cycle h C' (nextL C'.hL i); omega
  have h0 : A (C'.cyc i) x = 0 := by
    rcases h.binary (C'.cyc i) x with ha | ha
    · exact ha
    · exact absurd ha hnot
  exact ⟨hne, (h.symm x (C'.cyc i)).trans h0⟩

private theorem partition_sum_S_filter {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    (hS : S.card = 10) {L e : ℕ} (hLe : L + e = 10) (C' : CycleComponent A S L)
    (xs : Fin e → {u // u ∈ S}) (hxs_inj : Function.Injective (fun j => (xs j).1))
    (hdisj : ∀ (i : Fin L) (j : Fin e), C'.cyc i ≠ (xs j).1) (t : Fin 25) :
    (S.filter (fun s => A s t = 1)).card =
      (∑ i : Fin L, if A (C'.cyc i) t = 1 then 1 else 0) +
      ∑ j : Fin e, if A (xs j).1 t = 1 then 1 else 0 := by
  let sc := Finset.univ.image C'.cyc
  let sx := Finset.univ.image (fun j => (xs j).1)
  have hsc_sub : sc ⊆ S := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact C'.memS i
  have hsx_sub : sx ⊆ S := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩; exact (xs j).2
  have hdisj_sets : Disjoint sc sx := by
    rw [Finset.disjoint_left]
    intro u huc hux
    rcases Finset.mem_image.mp huc with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hux with ⟨j, _, hj⟩
    exact hdisj i j hj.symm
  have hsc_card : sc.card = L := by
    rw [Finset.card_image_of_injective _ C'.inj, Finset.card_fin]
  have hsx_card : sx.card = e := by
    rw [Finset.card_image_of_injective _ hxs_inj, Finset.card_fin]
  have hunion_eq : sc ∪ sx = S := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hsc_sub hsx_sub)
    rw [Finset.card_union_of_disjoint hdisj_sets, hsc_card, hsx_card, hS, hLe]
  have hfilter : S.filter (fun s => A s t = 1) =
      (sc.filter (fun s => A s t = 1)) ∪ (sx.filter (fun s => A s t = 1)) := by
    rw [← hunion_eq, Finset.filter_union]
  have hdisj_f : Disjoint (sc.filter (fun s => A s t = 1)) (sx.filter (fun s => A s t = 1)) :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_sets)
  rw [hfilter, Finset.card_union_of_disjoint hdisj_f]
  have h1 : (sc.filter (fun s => A s t = 1)).card =
      ∑ i : Fin L, if A (C'.cyc i) t = 1 then 1 else 0 := by
    rw [Finset.card_filter]
    exact Finset.sum_image (fun i₁ _ i₂ _ he => C'.inj he)
  have h2 : (sx.filter (fun s => A s t = 1)).card =
      ∑ j : Fin e, if A (xs j).1 t = 1 then 1 else 0 := by
    rw [Finset.card_filter]
    exact Finset.sum_image (fun j₁ _ j₂ _ he => hxs_inj he)
  rw [h1, h2]

/-! ## Bijections from `AutOK` / `EpOK` and `combinedMasks` testBit semantics -/

private theorem inv_lt_and_bijective {n : ℕ} {l : List ℕ} (hlen : l.length = n)
    (hsurj : ∀ z < n, l.any (· == z) = true) :
    (∀ k : Fin n, l.getD k.val 0 < n) ∧
    Function.Bijective (fun k : Fin n => (⟨l.getD k.val 0, by
      have hk := k.isLt
      have hmem : ∀ z ∈ Finset.range n, z ∈ Finset.univ.image (fun j : Fin n => l.getD j.val 0) := by
        intro z hz
        have hz' := hsurj z (Finset.mem_range.mp hz)
        rw [List.any_eq_true] at hz'
        rcases hz' with ⟨x, hx, heq⟩
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
        have hjn : j < n := hlen ▸ hj
        have hx_eq : x = z := beq_iff_eq.mp heq
        refine Finset.mem_image.mpr ⟨⟨j, hjn⟩, Finset.mem_univ _, ?_⟩
        simp [List.getD_eq_getElem?_getD, hj, hget, hx_eq]
      have hcard : (Finset.univ.image (fun j : Fin n => l.getD j.val 0)).card ≤
          (Finset.range n).card := by
        rw [Finset.card_range]
        exact le_trans Finset.card_image_le (by simp)
      have heq_set := Finset.eq_of_subset_of_card_le hmem hcard
      have hk_in : l.getD k.val 0 ∈ Finset.range n := by
        rw [heq_set]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      exact Finset.mem_range.mp hk_in⟩ : Fin n)) := by
  have hmem : ∀ z ∈ Finset.range n, z ∈ Finset.univ.image (fun j : Fin n => l.getD j.val 0) := by
    intro z hz
    have hz' := hsurj z (Finset.mem_range.mp hz)
    rw [List.any_eq_true] at hz'
    rcases hz' with ⟨x, hx, heq⟩
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
    have hjn : j < n := hlen ▸ hj
    have hx_eq : x = z := beq_iff_eq.mp heq
    refine Finset.mem_image.mpr ⟨⟨j, hjn⟩, Finset.mem_univ _, ?_⟩
    simp [List.getD_eq_getElem?_getD, hj, hget, hx_eq]
  have hcard : (Finset.univ.image (fun j : Fin n => l.getD j.val 0)).card ≤
      (Finset.range n).card := by
    rw [Finset.card_range]
    exact le_trans Finset.card_image_le (by simp)
  have heq_set := Finset.eq_of_subset_of_card_le hmem hcard
  have hlt : ∀ k : Fin n, l.getD k.val 0 < n := by
    intro k
    have hk_in : l.getD k.val 0 ∈ Finset.range n := by
      rw [heq_set]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    exact Finset.mem_range.mp hk_in
  refine ⟨hlt, ?_⟩
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun z => ?_, rfl⟩
  have hz' := hsurj z.val z.isLt
  rw [List.any_eq_true] at hz'
  rcases hz' with ⟨x, hx, heq⟩
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
  have hjn : j < n := hlen ▸ hj
  refine ⟨⟨j, hjn⟩, Fin.ext ?_⟩
  have hx_eq : x = z.val := beq_iff_eq.mp heq
  simp [List.getD_eq_getElem?_getD, hj, hget, hx_eq]

private theorem foldl_pow2_eq_sum (L : ℕ) (ecur : List ℕ) (z : ℕ) :
    (List.range ecur.length).foldl (fun acc i =>
      if fastBit14 (ecur.getD i 0) z then acc + pow2_14 (L + i) else acc) 0 =
    2 ^ L * ∑ i ∈ Finset.range ecur.length,
      if fastBit14 (ecur.getD i 0) z then 2 ^ i else 0 := by
  have hgen : ∀ n init : ℕ,
      (List.range n).foldl (fun acc i =>
        if fastBit14 (ecur.getD i 0) z then acc + pow2_14 (L + i) else acc) init =
      init + 2 ^ L * ∑ i ∈ Finset.range n,
        if fastBit14 (ecur.getD i 0) z then 2 ^ i else 0 := by
    intro n
    induction n with
    | zero => intro init; simp
    | succ n ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ, pow2_14_eq]
      by_cases hfb : fastBit14 (ecur.getD n 0) z = true
      · simp only [hfb, ↓reduceIte, mul_add, pow_add]
        ring
      · simp only [Bool.eq_false_iff.mpr hfb, Bool.false_eq_true, ↓reduceIte, add_zero]
  simpa using hgen ecur.length 0

private theorem testBit_base_add_pow2_mul (base q L k : ℕ) (hbase : base < 2 ^ L) :
    (base + 2 ^ L * q).testBit k =
      if k < L then base.testBit k else q.testBit (k - L) := by
  by_cases hkl : k < L
  · rw [if_pos hkl]
    have hdvd : 2 ^ (k + 1) ∣ 2 ^ L := Nat.pow_dvd_pow 2 hkl
    rcases hdvd with ⟨m, hm⟩
    have hmul : base + 2 ^ L * q = base + 2 ^ k * (2 * m * q) := by
      rw [hm, pow_succ]; ring
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.and_comm, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod, hmul,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.mul_assoc,
      Nat.add_mul_mod_self_left]
  · rw [if_neg hkl]
    have hkl_le : L ≤ k := Nat.not_lt.mp hkl
    have hk_eq : k = L + (k - L) := (Nat.add_sub_cancel' hkl_le).symm
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.and_comm, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
    conv_lhs => rw [hk_eq, pow_add, ← Nat.div_div_eq_div_mul]
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hbase, zero_add]

private theorem testBit_combinedMasks_getD {L : ℕ} (base : ℕ) (hbase : base < 2 ^ L)
    (inv : List ℕ) (ecur : List ℕ) (w a : ℕ) (hw : w < 14)
    (hbase_eq : base = (targetMasks L).getD w 0) :
    ((combinedMasks L inv ecur).getD w 0).testBit a =
      if a < L then ((targetMasks L).getD w 0).testBit a
      else if a - L < ecur.length then fastBit14 (ecur.getD (a - L) 0) (inv.getD w 0)
      else false := by
  unfold combinedMasks
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw,
    Option.map_some, Option.getD_some]
  simp only [← List.getD_eq_getElem?_getD]
  rw [← hbase_eq, foldl_pow2_eq_sum]
  rw [testBit_base_add_pow2_mul base _ L a hbase]
  by_cases ha : a < L
  · rw [if_pos ha, if_pos ha, hbase_eq]
  · rw [if_neg ha, if_neg ha,
      testBit_sum_range_pow2 (fun i => fastBit14 (ecur.getD i 0) (inv.getD w 0))
        ecur.length (a - L)]

/-! ## Canonical `longK` match table -/

private def longKMatch (g L : ℕ) (hL7 : 7 ≤ L) (hL10 : L ≤ 10) (edge : Bool) : Bool :=
  (List.finRange 10).all fun a =>
    (List.finRange 10).all fun b =>
      let lhs := ((longK g).getD a.val 0).testBit b.val
      let rhs :=
        if ha : a.val < L then
          if hb : b.val < L then
            decide (b.val = (prevL hL7 ⟨a.val, ha⟩).val ∨ b.val = (nextL hL7 ⟨a.val, ha⟩).val)
          else false
        else
          if hb : b.val < L then false
          else edge && decide ((a.val - L = 0 ∧ b.val - L = 1) ∨ (a.val - L = 1 ∧ b.val - L = 0))
      lhs == rhs

private theorem longK14_match : longKMatch 14 7 (by omega) (by omega) false = true := by decide
private theorem longK15_match : longKMatch 15 7 (by omega) (by omega) true = true := by decide
private theorem longK16_match : longKMatch 16 8 (by omega) (by omega) false = true := by decide
private theorem longK17_match : longKMatch 17 8 (by omega) (by omega) true = true := by decide
private theorem longK18_match : longKMatch 18 9 (by omega) (by omega) false = true := by decide

/-! ## Generic bridge from `(C', β)` and witness `(aut, ep, M)` to `False` -/

private theorem close_of_extra_witness {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10)
    (hroot : RootedSetup A r S T) (hS : S.card = 10) (hT : T.card = 14)
    {L e g : ℕ} (hL : L ∈ ([7, 8, 9] : List ℕ)) (hL7 : 7 ≤ L) (hL10 : L ≤ 10)
    (hLe : L + e = 10) (edge : Bool) (hlong : longKMatch g L hL7 hL10 edge = true)
    (hKlen : (longK g).length = 10)
    (C' : CycleComponent A S L) (β : Fin 14 ≃ {z // z ∈ T})
    (hmask : ∀ z : Fin 14, maskOf C' (β z).1 = (targetMasks L).getD z.val 0)
    (xs : Fin e → {u // u ∈ S}) (hxs_inj : Function.Injective (fun j => (xs j).1))
    (hxs_sum : ∀ j : Fin e, (∑ s ∈ S, A (xs j).1 s) ≤ 1)
    (hxs_adj : ∀ j₁ j₂ : Fin e,
      decide (A (xs j₁).1 (xs j₂).1 = 1) =
        (edge && decide ((j₁.val = 0 ∧ j₂.val = 1) ∨ (j₁.val = 1 ∧ j₂.val = 0))))
    (adj : List ℕ) (hadj_len : adj.length = e)
    (hadj_ep : (epList adj).all (EpOK adj) = true)
    (hadj_edge : ∀ j₁ j₂ k₁ k₂ : Fin e, (j₁ = j₂ ↔ k₁ = k₂) →
      adj.getD k₁.val 0 = adj.getD j₁.val 0 →
      adj.getD k₂.val 0 = adj.getD j₂.val 0 →
      (edge && decide ((j₁.val = 0 ∧ j₂.val = 1) ∨ (j₁.val = 1 ∧ j₂.val = 0))) =
        (edge && decide ((k₁.val = 0 ∧ k₂.val = 1) ∨ (k₁.val = 1 ∧ k₂.val = 0))))
    (aut : Bool × ℕ × List ℕ) (haut : aut ∈ autList L)
    (ep : List ℕ) (hep : ep ∈ epList adj)
    (M : List ℕ) (hMmem : (g, M) ∈ allEntries)
    (hMeq : M = combinedMasks L aut.2.2
      (ep.map fun j => ((List.finRange e).map fun i => extMask A β (xs i).1).getD j 0)) :
    False := by
  have hdisj : ∀ (i : Fin L) (j : Fin e), C'.cyc i ≠ (xs j).1 := fun i j heq =>
    (extra_disjoint_cycle h C' (xs j).2 (hxs_sum j) i).1 heq.symm
  have hA_cx : ∀ (i : Fin L) (j : Fin e), A (C'.cyc i) (xs j).1 = 0 := fun i j =>
    (h.symm (C'.cyc i) (xs j).1).trans (extra_disjoint_cycle h C' (xs j).2 (hxs_sum j) i).2
  have hA_xc : ∀ (j : Fin e) (i : Fin L), A (xs j).1 (C'.cyc i) = 0 := fun j i =>
    (extra_disjoint_cycle h C' (xs j).2 (hxs_sum j) i).2
  -- Extract `AutOK` and `EpOK`
  have hautOK : AutOK L aut = true :=
    List.all_eq_true.mp (List.all_eq_true.mp autList_ok L hL) aut haut
  simp only [AutOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hautOK
  rcases hautOK with ⟨⟨⟨_, hinv_len⟩, hinv_surj⟩, hinv_mask⟩
  have hinv_surj' : ∀ z < 14, aut.2.2.any (· == z) = true := fun z hz =>
    List.all_eq_true.mp hinv_surj z (List.mem_range.mpr hz)
  obtain ⟨hinv_lt, hinv_bij⟩ := inv_lt_and_bijective hinv_len hinv_surj'
  let invEquiv : Fin 14 ≃ Fin 14 := Equiv.ofBijective
    (fun k => ⟨aut.2.2.getD k.val 0, hinv_lt k⟩) hinv_bij
  have hepOK : EpOK adj ep = true := List.all_eq_true.mp hadj_ep ep hep
  simp only [EpOK, Bool.and_eq_true, beq_iff_eq] at hepOK
  rcases hepOK with ⟨⟨hep_len, hep_surj⟩, hep_adj⟩
  have hep_len' : ep.length = e := hep_len.trans hadj_len
  have hep_surj' : ∀ i < e, ep.any (· == i) = true := fun i hi =>
    List.all_eq_true.mp hep_surj i (List.mem_range.mpr (hadj_len.symm ▸ hi))
  obtain ⟨hep_lt, hep_bij⟩ := inv_lt_and_bijective hep_len' hep_surj'
  let epEquiv : Fin e ≃ Fin e := Equiv.ofBijective
    (fun k => ⟨ep.getD k.val 0, hep_lt k⟩) hep_bij
  -- Dihedral cycle `C''` and anchor bijections `α''`, `β''`
  let C'' : CycleComponent A S L := dihedralCycle C' aut.1 aut.2.1
  let β'' : Fin 14 ≃ {z // z ∈ T} := invEquiv.trans β
  have hmask'' : ∀ w : Fin 14, maskOf C'' (β'' w).1 = (targetMasks L).getD w.val 0 := by
    intro w
    dsimp [C'', β'', invEquiv]
    rw [maskOf_dihedral, hmask]
    have hw' := List.all_eq_true.mp hinv_mask w.val (List.mem_range.mpr w.isLt)
    simp only [beq_iff_eq] at hw'
    exact hw'
  let αFun : Fin 10 → {u // u ∈ S} := fun a =>
    if ha : a.val < L then ⟨C''.cyc ⟨a.val, ha⟩, C''.memS _⟩
    else xs (epEquiv ⟨a.val - L, by omega⟩)
  have hα_inj : Function.Injective αFun := by
    intro a b hab
    dsimp only [αFun] at hab
    by_cases ha : a.val < L <;> by_cases hb : b.val < L
    · simp only [dif_pos ha, dif_pos hb] at hab
      have hsub := C''.inj (congrArg Subtype.val hab)
      exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) hsub)
    · simp only [dif_pos ha, dif_neg hb] at hab
      dsimp only [C'', dihedralCycle] at hab
      exact absurd (congrArg Subtype.val hab) (hdisj _ _)
    · simp only [dif_neg ha, dif_pos hb] at hab
      dsimp only [C'', dihedralCycle] at hab
      exact absurd (congrArg Subtype.val hab).symm (hdisj _ _)
    · simp only [dif_neg ha, dif_neg hb] at hab
      have he1 := epEquiv.injective (hxs_inj (congrArg Subtype.val hab))
      have he2 := congrArg Fin.val he1
      dsimp only at he2
      exact Fin.ext (by omega)
  have hα_bij : Function.Bijective αFun := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hα_inj, ?_⟩
    simp [Fintype.card_coe, hS]
  let α'' : Fin 10 ≃ {u // u ∈ S} := Equiv.ofBijective αFun hα_bij
  -- Verify `hK` against `longK g`
  have hK : ∀ a b : Fin 10,
      ((longK g).getD a.val 0).testBit b.val = decide (A (α'' a).1 (α'' b).1 = 1) := by
    intro a b
    unfold longKMatch at hlong
    rw [List.all_eq_true] at hlong
    have hmatch := List.all_eq_true.mp (hlong a (List.mem_finRange a)) b (List.mem_finRange b)
    simp only [beq_iff_eq] at hmatch
    rw [hmatch]
    simp only [α'', Equiv.ofBijective_apply, αFun]
    by_cases ha : a.val < L <;> by_cases hb : b.val < L
    · simp only [dif_pos ha, dif_pos hb]
      have hA := C''.adjS ⟨a.val, ha⟩ (C''.cyc ⟨b.val, hb⟩) (C''.memS _)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [hA]
      constructor
      · rintro (hprev | hnext)
        · left; exact congrArg C''.cyc (Fin.ext hprev)
        · right; exact congrArg C''.cyc (Fin.ext hnext)
      · rintro (hc | hc)
        · left; exact congrArg Fin.val (C''.inj hc)
        · right; exact congrArg Fin.val (C''.inj hc)
    · simp only [dif_pos ha, dif_neg hb]
      have h0 : A (C''.cyc ⟨a.val, ha⟩) (xs (epEquiv ⟨b.val - L, by omega⟩)).1 = 0 := by
        dsimp only [C'', dihedralCycle]
        exact hA_cx _ _
      simp [h0]
    · simp only [dif_neg ha, dif_pos hb]
      have h0 : A (xs (epEquiv ⟨a.val - L, by omega⟩)).1 (C''.cyc ⟨b.val, hb⟩) = 0 := by
        dsimp only [C'', dihedralCycle]
        exact hA_xc _ _
      simp [h0]
    · simp only [dif_neg ha, dif_neg hb]
      symm
      rw [hxs_adj]
      let j₁ : Fin e := ⟨a.val - L, by omega⟩
      let j₂ : Fin e := ⟨b.val - L, by omega⟩
      have hadj1 : adj.getD (epEquiv j₁).val 0 = adj.getD j₁.val 0 := by
        dsimp [epEquiv, j₁]
        exact beq_iff_eq.mp (List.all_eq_true.mp hep_adj (a.val - L) (List.mem_range.mpr (by omega)))
      have hadj2 : adj.getD (epEquiv j₂).val 0 = adj.getD j₂.val 0 := by
        dsimp [epEquiv, j₂]
        exact beq_iff_eq.mp (List.all_eq_true.mp hep_adj (b.val - L) (List.mem_range.mpr (by omega)))
      exact (hadj_edge j₁ j₂ (epEquiv j₁) (epEquiv j₂) epEquiv.injective.eq_iff.symm hadj1 hadj2).symm
  -- Verify `M.length = 14` and `hM` against `combinedMasks`
  have hMlen : M.length = 14 := by
    rw [hMeq]; simp [combinedMasks]
  have hM : ∀ (w : Fin 14) (a : Fin 10),
      (M.getD w.val 0).testBit a.val = decide (A (α'' a).1 (β'' w).1 = 1) := by
    intro w a
    let curList := (List.finRange e).map fun i => extMask A β (xs i).1
    let ecur := ep.map fun j => curList.getD j 0
    have hecur_len : ecur.length = e := by simp [ecur, hep_len']
    have hbase_lt : maskOf C'' (β'' w).1 < 2 ^ L := by
      have h1 := maskOf_lt C'' (β'' w).1
      rwa [Nat.shiftLeft_eq, one_mul] at h1
    rw [hMeq]
    have htb := testBit_combinedMasks_getD (maskOf C'' (β'' w).1) hbase_lt aut.2.2 ecur w.val a.val
      w.isLt (hmask'' w)
    rw [htb]
    simp only [α'', Equiv.ofBijective_apply, αFun]
    by_cases ha : a.val < L
    · simp only [dif_pos ha]
      rw [if_pos ha, ← hmask'' w, testBit_maskOf C'' (β'' w).1 ha]
    · simp only [dif_neg ha]
      have hal : a.val - L < ecur.length := by rw [hecur_len]; omega
      rw [if_neg ha, if_pos hal]
      have hj_lt : a.val - L < ep.length := by rw [hep_len']; omega
      have hecur_get : ecur.getD (a.val - L) 0 = extMask A β (xs (epEquiv ⟨a.val - L, by omega⟩)).1 := by
        simp only [ecur, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hj_lt, Option.map_some, Option.getD_some]
        have hep_val : ep[a.val - L]'hj_lt = (epEquiv ⟨a.val - L, by omega⟩).val := by
          dsimp [epEquiv]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
        rw [hep_val]
        simp only [curList, List.getElem?_map,
          List.getElem?_eq_getElem (by simp : (epEquiv ⟨a.val - L, by omega⟩).val < (List.finRange e).length),
          List.getElem_finRange, Option.map_some, Option.getD_some]
        rfl
      rw [hecur_get]
      have hinv_val : aut.2.2.getD w.val 0 = (invEquiv w).val := rfl
      rw [hinv_val, fastBit14_extMask]
      dsimp [β'']
      rfl
  obtain ⟨cert, hchk⟩ := Deg10Certs.exclude_of_all_mem hMmem
  exact Deg10Certs.exclude_long_entry h hmax hroot hS hT α'' β'' g M cert hMlen hK hM hchk hKlen

/-! ## Extra-vertex local constraint helpers -/

private theorem extra_single_bounds {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10)
    (hroot : RootedSetup A r S T) {L : ℕ} (hL : L ∈ ([7, 8, 9] : List ℕ))
    (C' : CycleComponent A S L) (hdeg9 : ∀ i : Fin L, deg A (C'.cyc i) = 9)
    (β : Fin 14 ≃ {z // z ∈ T})
    (hmask : ∀ z : Fin 14, maskOf C' (β z).1 = (targetMasks L).getD z.val 0)
    (x : Fin 25) (hxS : x ∈ S) (hdeg_s : ℕ)
    (hx_sum : (∑ s ∈ S, A x s) = (hdeg_s : ℤ)) (hdeg_s_le : hdeg_s ≤ 1) :
    extMask A β x < 2 ^ 14 ∧
    bitCount14 (extMask A β x) ≤ 9 - hdeg_s ∧
    6 - hdeg_s ≤ bitCount14 (extMask A β x) ∧
    (∀ c ∈ colsList L, 5 - hdeg_s ≤ bitCount14 (extMask A β x) - interCount14 (extMask A β x) c) := by
  have hlt := extMask_lt A β x
  have hbc : bitCount14 (extMask A β x) = (extNbrs A T x).card := bitCount14_extMask A β x
  have hcard := extra_extNbrs_card h hroot hxS
  have hlo7 := minimum_degree_ge_seven_of_cap A h hmax x
  have hhi10 := hmax x
  have hhi : bitCount14 (extMask A β x) ≤ 9 - hdeg_s := by omega
  have hlo : 6 - hdeg_s ≤ bitCount14 (extMask A β x) := by omega
  refine ⟨hlt, hhi, hlo, ?_⟩
  intro c hc
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hc
  have hkL : k < L := by rw [← (colsList_spec L hL).1]; exact hk
  have hc_eq : c = (colsList L).getD k 0 := by simp [List.getD_eq_getElem?_getD, hk, hget]
  rw [hc_eq, interCount14_extMask_col A hL C' β hmask x ⟨k, hkL⟩]
  have hblue := (extra_disjoint_cycle h C' hxS (by omega) ⟨k, hkL⟩).2
  have hne := (extra_disjoint_cycle h C' hxS (by omega) ⟨k, hkL⟩).1
  have hcc := extra_cycle_common_le h hroot hxS (C'.memS ⟨k, hkL⟩) hne hblue (hdeg9 ⟨k, hkL⟩)
  omega

private theorem extra_maxColDegOK {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10)
    (hroot : RootedSetup A r S T) (hS : S.card = 10)
    {L e : ℕ} (hLe : L + e = 10) (htarg : (targetMasks L).length = 14)
    (C' : CycleComponent A S L) (β : Fin 14 ≃ {z // z ∈ T})
    (hmask : ∀ z : Fin 14, maskOf C' (β z).1 = (targetMasks L).getD z.val 0)
    (xs : Fin e → {u // u ∈ S}) (hxs_inj : Function.Injective (fun j => (xs j).1))
    (hdisj : ∀ (i : Fin L) (j : Fin e), C'.cyc i ≠ (xs j).1) :
    maxColDegOK L ((List.finRange e).map fun j => extMask A β (xs j).1) = true := by
  refine maxColDegOK_of_forall htarg (fun v hv => ?_)
  have h6 := ext_S_deg_le_six h hmax hroot hS (β ⟨v, hv⟩).2
  have hpart := partition_sum_S_filter hS hLe C' xs hxs_inj hdisj (β ⟨v, hv⟩).1
  have hbase : bitCount14 ((targetMasks L).getD v 0) =
      ∑ i : Fin L, if A (C'.cyc i) (β ⟨v, hv⟩).1 = 1 then 1 else 0 := by
    rw [← hmask ⟨v, hv⟩]
    unfold bitCount14
    have hsplit : Finset.range 14 = Finset.range L ∪ (Finset.range 14 \ Finset.range L) :=
      (Finset.union_sdiff_of_subset (Finset.range_mono (by omega : L ≤ 14))).symm
    have hdisj_r : Disjoint (Finset.range L) (Finset.range 14 \ Finset.range L) := Finset.disjoint_sdiff
    rw [hsplit, Finset.sum_union hdisj_r]
    have htail : (∑ i ∈ Finset.range 14 \ Finset.range L,
        if fastBit14 (maskOf C' (β ⟨v, hv⟩).1) i then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hiL : L ≤ i := by
        simp only [Finset.mem_sdiff, Finset.mem_range] at hi; omega
      rw [fastBit14_eq_testBit, testBit_maskOf_ge C' _ hiL]
      simp
    rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range (fun i =>
      if fastBit14 (maskOf C' (β ⟨v, hv⟩).1) i then 1 else 0)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [fastBit14_eq_testBit, testBit_maskOf C' _ i.isLt]
    simp
  have hex : ((List.finRange e).map fun j => extMask A β (xs j).1).countP
      (fun p => fastBit14 p v) =
      ∑ j : Fin e, if A (xs j).1 (β ⟨v, hv⟩).1 = 1 then 1 else 0 := by
    rw [List.countP_map, List.countP_eq_length_filter]
    dsimp only [Function.comp_def]
    have hcard : ((List.finRange e).filter (fun j => fastBit14 (extMask A β (xs j).1) v)).length =
        ((Finset.univ.filter (fun j : Fin e =>
          fastBit14 (extMask A β (xs j).1) v = true))).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange e).filter _)]
      congr 1; ext j; simp
    rw [hcard, Finset.card_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hfb : fastBit14 (extMask A β (xs j).1) v = decide (A (xs j).1 (β ⟨v, hv⟩).1 = 1) :=
      fastBit14_extMask A β (xs j).1 ⟨v, hv⟩
    simp [hfb]
  omega

/-! ## Case-by-case closure of all six long-cycle profiles -/

private theorem hok_C10 :
    canonCycleOK 10 (by omega) (by omega) [Comp.cycle 10] = true := by decide

private theorem hok_P1_C9 :
    canonCycleOK 9 (by omega) (by omega) [Comp.path 1, Comp.cycle 9] = true := by decide

private theorem close_C10 {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10)
    (hroot : RootedSetup A r S T) (hS : S.card = 10)
    {φ : Fin 25 → Fin 10}
    (hL : ProfileLabeling A S 10 [Comp.cycle 10] φ) : False := by
  let C := cycleComponentOfLabeling hL 10 (by omega) (by omega) hok_C10
  exact exclude_of_cycleCerts h hmax hroot hS C (fun _ hd => Deg10CycleCover.L10.all_certified hd)

private theorem close_P1_C9 {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10)
    (hroot : RootedSetup A r S T) (hS : S.card = 10) (hT : T.card = 14)
    {φ : Fin 25 → Fin 10}
    (hL : ProfileLabeling A S 10 [Comp.path 1, Comp.cycle 9] φ) : False := by
  let C := cycleComponentOfLabeling hL 9 (by omega) (by omega) hok_P1_C9
  obtain ⟨C', β, hdeg9, hmask⟩ := forced_target_of_cycleCerts h hmax hroot hS hT C
    (by decide) (fun _ hd => Deg10CycleCover.L9.all_certified hd)
  let ψ := equivOfLabeling hL
  let xs : Fin 1 → {u // u ∈ S} := fun _ => ψ 0
  have hxs_inj : Function.Injective (fun j => (xs j).1) := fun a b _ => Fin.ext (by omega)
  have hsum0 : (∑ s ∈ S, A (xs 0).1 s) = 0 := by
    rw [← sum_equiv_finset S ψ (fun s => A (ψ 0).1 s)]
    have h0 : ∀ b : Fin 10, canonAdj 10 [Comp.path 1, Comp.cycle 9] 0 b = 0 := by decide
    simp [ψ, adj_equivOfLabeling hL, h0]
  have hdisj : ∀ (i : Fin 9) (j : Fin 1), C'.cyc i ≠ (xs j).1 := fun i j heq =>
    (extra_disjoint_cycle h C' (xs j).2 (by rw [Fin.fin_one_eq_zero j]; omega) i).1 heq.symm
  have hb := extra_single_bounds h hmax hroot (by decide) C' hdeg9 β hmask (xs 0).1 (xs 0).2
    0 hsum0 (by omega)
  have hdegOK := extra_maxColDegOK h hmax hroot hS (by omega) (by decide) C' β hmask xs
    hxs_inj hdisj
  have hxs_adj : ∀ j₁ j₂ : Fin 1,
      decide (A (xs j₁).1 (xs j₂).1 = 1) =
        (false && decide ((j₁.val = 0 ∧ j₂.val = 1) ∨ (j₁.val = 1 ∧ j₂.val = 0))) := by
    intro j₁ j₂
    fin_cases j₁; fin_cases j₂
    simp [h.loopless]
  have hdegOK' : maxColDegOK 9 [extMask A β (xs 0).1] = true := by
    simpa [List.finRange] using hdegOK
  obtain ⟨aut, haut, ep, hep, M, hMmem, hMeq⟩ := G18.cover hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hdegOK'
  exact close_of_extra_witness h hmax hroot hS hT (by decide) (by omega) (by omega) (by omega)
    false longK18_match (by decide) C' β hmask xs hxs_inj
    (fun j => by rw [Fin.fin_one_eq_zero j]; omega) hxs_adj [0] rfl epList_ok
    (fun _ _ _ _ _ _ _ => rfl) aut haut ep hep M hMmem (by simpa [List.finRange] using hMeq)

private theorem close_pair_C8 {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10)
    (hroot : RootedSetup A r S T) (hS : S.card = 10) (hT : T.card = 14)
    {cs : List Comp} {φ : Fin 25 → Fin 10}
    (hL : ProfileLabeling A S 10 cs φ)
    (hok : canonCycleOK 8 (by omega) (by omega) cs = true)
    (edge : Bool) {hval : ℕ} (hval_eq : hval = if edge then 1 else 0) {g : ℕ}
    (hlong : longKMatch g 8 (by omega) (by omega) edge = true)
    (hKlen : (longK g).length = 10)
    (hcanon_e : ∀ a : Fin 2, ∀ b : Fin 10,
      canonAdj 10 cs ⟨a.val, by omega⟩ b =
        if a.val ≠ b.val ∧ edge ∧ b.val < 2 then 1 else 0)
    (hcov : ∀ (p0 p1 : ℕ),
      p0 < 2 ^ 14 → bitCount14 p0 ≤ 9 - hval → 6 - hval ≤ bitCount14 p0 →
      (∀ c ∈ colsList 8, 5 - hval ≤ bitCount14 p0 - interCount14 p0 c) →
      p1 < 2 ^ 14 → bitCount14 p1 ≤ 9 - hval → 6 - hval ≤ bitCount14 p1 →
      (∀ c ∈ colsList 8, 5 - hval ≤ bitCount14 p1 - interCount14 p1 c) →
      p0 ≤ p1 →
      (if edge then interCount14 p0 p1 ≤ 1
       else interCount14 p0 p1 + 13 ≤ bitCount14 p0 + bitCount14 p1) →
      maxColDegOK 8 [p0, p1] = true →
      ∃ aut ∈ autList 8, ∃ ep ∈ epList [hval, hval], ∃ M,
        (g, M) ∈ allEntries ∧
        M = combinedMasks 8 aut.2.2 (ep.map fun j => [p0, p1].getD j 0)) : False := by
  let C := cycleComponentOfLabeling hL 8 (by omega) (by omega) hok
  obtain ⟨C', β, hdeg9, hmask⟩ := forced_target_of_cycleCerts h hmax hroot hS hT C
    (by decide) (fun _ hd => Deg10CycleCover.L8.all_certified hd)
  let ψ := equivOfLabeling hL
  let u0 := ψ 0
  let u1 := ψ 1
  have hu_ne : u0.1 ≠ u1.1 := fun heq => by
    have := congrArg Fin.val (ψ.injective (Subtype.ext heq))
    omega
  have hsum_u : ∀ a : Fin 2, (∑ s ∈ S, A (ψ ⟨a.val, by omega⟩).1 s) = (hval : ℤ) := by
    intro a
    rw [← sum_equiv_finset S ψ (fun s => A (ψ ⟨a.val, by omega⟩).1 s)]
    have hcongr : (∑ b : Fin 10, A (ψ ⟨a.val, by omega⟩).1 (ψ b).1) =
        ∑ b : Fin 10, if a.val ≠ b.val ∧ edge ∧ b.val < 2 then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [adj_equivOfLabeling hL, hcanon_e a b]
    rw [hcongr, hval_eq]
    fin_cases a <;> cases edge <;> decide
  have hA01 : A u0.1 u1.1 = if edge then 1 else 0 := by
    change A (ψ 0).1 (ψ 1).1 = _
    rw [adj_equivOfLabeling hL]
    simpa using hcanon_e 0 1
  let xs : Fin 2 → {u // u ∈ S} := fun j =>
    if extMask A β u0.1 ≤ extMask A β u1.1 then (if j.val = 0 then u0 else u1)
    else (if j.val = 0 then u1 else u0)
  have hxs_inj : Function.Injective (fun j => (xs j).1) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    all_goals dsimp [xs] at hab; try split_ifs at hab
    all_goals first | rfl | exact absurd hab hu_ne | exact absurd hab.symm hu_ne |
      exact absurd hab hu_ne.symm | exact absurd hab.symm hu_ne.symm
  have hxs_sum : ∀ j : Fin 2, (∑ s ∈ S, A (xs j).1 s) = (hval : ℤ) := by
    intro j
    fin_cases j <;> dsimp [xs] <;> split_ifs <;>
      first | simpa using hsum_u 0 | simpa using hsum_u 1
  have hval_le : hval ≤ 1 := by cases edge <;> simp at hval_eq <;> omega
  have hdisj : ∀ (i : Fin 8) (j : Fin 2), C'.cyc i ≠ (xs j).1 := fun i j heq =>
    (extra_disjoint_cycle h C' (xs j).2 (by have := hxs_sum j; have := hval_le; omega) i).1 heq.symm
  have hb0 := extra_single_bounds h hmax hroot (by decide) C' hdeg9 β hmask (xs 0).1 (xs 0).2
    hval (hxs_sum 0) hval_le
  have hb1 := extra_single_bounds h hmax hroot (by decide) C' hdeg9 β hmask (xs 1).1 (xs 1).2
    hval (hxs_sum 1) hval_le
  have hle01 : extMask A β (xs 0).1 ≤ extMask A β (xs 1).1 := by
    dsimp [xs]
    change extMask A β (if extMask A β u0.1 ≤ extMask A β u1.1 then u0 else u1).1 ≤
      extMask A β (if extMask A β u0.1 ≤ extMask A β u1.1 then u1 else u0).1
    split_ifs <;> omega
  have hxs_ne01 : (xs 0).1 ≠ (xs 1).1 := fun he =>
    absurd (hxs_inj he) (by decide)
  have hxs_A01 : A (xs 0).1 (xs 1).1 = if edge then 1 else 0 := by
    by_cases hcmp : extMask A β u0.1 ≤ extMask A β u1.1
    · simp only [xs, hcmp, ↓reduceIte, Fin.val_zero, Fin.val_one]
      norm_num
      exact hA01
    · simp only [xs, hcmp, ↓reduceIte, Fin.val_zero, Fin.val_one]
      norm_num
      rw [h.symm]; exact hA01
  have hinter : if edge then interCount14 (extMask A β (xs 0).1) (extMask A β (xs 1).1) ≤ 1
      else interCount14 (extMask A β (xs 0).1) (extMask A β (xs 1).1) + 13 ≤
        bitCount14 (extMask A β (xs 0).1) + bitCount14 (extMask A β (xs 1).1) := by
    rw [interCount14_extMask, bitCount14_extMask, bitCount14_extMask]
    have hex := extra_extra_common_le h hroot (xs 0).2 (xs 1).2 hxs_ne01
    cases edge
    · simp only [Bool.false_eq_true, ↓reduceIte] at hxs_A01 ⊢
      have := hex.2 hxs_A01
      rw [hxs_sum 0, hxs_sum 1] at this
      have hv0 : hval = 0 := by simpa using hval_eq
      omega
    · simp only [↓reduceIte] at hxs_A01 ⊢
      exact_mod_cast hex.1 hxs_A01
  have hdegOK := extra_maxColDegOK h hmax hroot hS (by omega) (by decide) C' β hmask xs
    hxs_inj hdisj
  have hdegOK' : maxColDegOK 8 [extMask A β (xs 0).1, extMask A β (xs 1).1] = true := by
    simpa [List.finRange] using hdegOK
  obtain ⟨aut, haut, ep, hep, M, hMmem, hMeq⟩ := hcov _ _
    hb0.1 hb0.2.1 hb0.2.2.1 hb0.2.2.2
    hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2
    hle01 hinter hdegOK'
  have hxs_adj : ∀ j₁ j₂ : Fin 2,
      decide (A (xs j₁).1 (xs j₂).1 = 1) =
        (edge && decide ((j₁.val = 0 ∧ j₂.val = 1) ∨ (j₁.val = 1 ∧ j₂.val = 0))) := by
    intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂
    · simp [h.loopless]
    · cases edge <;> simp [hxs_A01]
    · rw [h.symm]; cases edge <;> simp [hxs_A01]
    · simp [h.loopless]
  have hep_ok : (epList [hval, hval]).all (EpOK [hval, hval]) = true := by
    subst hval_eq; cases edge <;> exact List.all_eq_true.mp epList_ok _ (by decide)
  exact close_of_extra_witness h hmax hroot hS hT (by decide) (by omega) (by omega) (by omega)
    edge hlong hKlen C' β hmask xs hxs_inj (fun j => by have := hxs_sum j; omega) hxs_adj
    [hval, hval] rfl hep_ok
    (fun j₁ j₂ k₁ k₂ heq _ _ => by
      fin_cases j₁ <;> fin_cases j₂ <;> fin_cases k₁ <;> fin_cases k₂ <;> cases edge <;>
        simp at heq ⊢)
    aut haut ep hep M hMmem (by simpa [List.finRange] using hMeq)

private theorem hok_P1_P2_C7 :
    canonCycleOK 7 (by omega) (by omega) [Comp.path 1, Comp.path 2, Comp.cycle 7] = true := by
  decide

private theorem hok_3P1_C7 :
    canonCycleOK 7 (by omega) (by omega) [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 7] = true := by
  decide

private theorem hok_C8_2P1 :
    canonCycleOK 8 (by omega) (by omega) [Comp.path 1, Comp.path 1, Comp.cycle 8] = true := by
  decide

private theorem hcanon_C8_2P1 : ∀ a : Fin 2, ∀ b : Fin 10,
    canonAdj 10 [Comp.path 1, Comp.path 1, Comp.cycle 8] ⟨a.val, by omega⟩ b =
      if a.val ≠ b.val ∧ false ∧ b.val < 2 then 1 else 0 := by
  decide

private theorem hok_C8_P2 :
    canonCycleOK 8 (by omega) (by omega) [Comp.path 2, Comp.cycle 8] = true := by
  decide

private theorem hcanon_C8_P2 : ∀ a : Fin 2, ∀ b : Fin 10,
    canonAdj 10 [Comp.path 2, Comp.cycle 8] ⟨a.val, by omega⟩ b =
      if a.val ≠ b.val ∧ true ∧ b.val < 2 then 1 else 0 := by
  decide

private theorem close_P1_P2_C7 {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10)
    (hroot : RootedSetup A r S T) (hS : S.card = 10) (hT : T.card = 14)
    {φ : Fin 25 → Fin 10}
    (hL : ProfileLabeling A S 10 [Comp.path 1, Comp.path 2, Comp.cycle 7] φ) : False := by
  let C := cycleComponentOfLabeling hL 7 (by omega) (by omega) hok_P1_P2_C7
  obtain ⟨C', β, hdeg9, hmask⟩ := forced_target_of_cycleCerts h hmax hroot hS hT C
    (by decide) (fun _ hd => Deg10CycleCover.L7.all_certified hd)
  let ψ := equivOfLabeling hL
  let u0 := ψ 1
  let u1 := ψ 2
  let u2 := ψ 0
  have hne01 : u0.1 ≠ u1.1 := fun he => by
    have := congrArg Fin.val (ψ.injective (Subtype.ext he)); omega
  have hne02 : u0.1 ≠ u2.1 := fun he => by
    have := congrArg Fin.val (ψ.injective (Subtype.ext he)); omega
  have hne12 : u1.1 ≠ u2.1 := fun he => by
    have := congrArg Fin.val (ψ.injective (Subtype.ext he)); omega
  have hsum_0 : (∑ s ∈ S, A (ψ 0).1 s) = 0 := by
    rw [← sum_equiv_finset S ψ (fun s => A (ψ 0).1 s)]
    have h0 : ∀ b : Fin 10, canonAdj 10 [Comp.path 1, Comp.path 2, Comp.cycle 7] 0 b = 0 := by
      decide
    simp [ψ, adj_equivOfLabeling hL, h0]
  have hsum_1 : (∑ s ∈ S, A (ψ 1).1 s) = 1 := by
    rw [← sum_equiv_finset S ψ (fun s => A (ψ 1).1 s)]
    have h1 : (∑ b : Fin 10, canonAdj 10 [Comp.path 1, Comp.path 2, Comp.cycle 7] 1 b) = 1 := by
      decide
    simpa [ψ, adj_equivOfLabeling hL] using h1
  have hsum_2 : (∑ s ∈ S, A (ψ 2).1 s) = 1 := by
    rw [← sum_equiv_finset S ψ (fun s => A (ψ 2).1 s)]
    have h2 : (∑ b : Fin 10, canonAdj 10 [Comp.path 1, Comp.path 2, Comp.cycle 7] 2 b) = 1 := by
      decide
    simpa [ψ, adj_equivOfLabeling hL] using h2
  have hA12 : A u0.1 u1.1 = 1 := by
    change A (ψ 1).1 (ψ 2).1 = 1; rw [adj_equivOfLabeling hL]; decide
  have hA10 : A u0.1 u2.1 = 0 := by
    change A (ψ 1).1 (ψ 0).1 = 0; rw [adj_equivOfLabeling hL]; decide
  have hA20 : A u1.1 u2.1 = 0 := by
    change A (ψ 2).1 (ψ 0).1 = 0; rw [adj_equivOfLabeling hL]; decide
  let xs : Fin 3 → {u // u ∈ S} := fun j =>
    if j.val = 0 then (if extMask A β u0.1 ≤ extMask A β u1.1 then u0 else u1)
    else if j.val = 1 then (if extMask A β u0.1 ≤ extMask A β u1.1 then u1 else u0)
    else u2
  have hxs_inj : Function.Injective (fun j => (xs j).1) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    all_goals dsimp [xs] at hab; try split_ifs at hab
    all_goals first | rfl | exact absurd hab hne01 | exact absurd hab.symm hne01 |
      exact absurd hab hne02 | exact absurd hab.symm hne02 |
      exact absurd hab hne12 | exact absurd hab.symm hne12
  have hxs_sum : ∀ j : Fin 3, (∑ s ∈ S, A (xs j).1 s) =
      if j.val = 0 then (1 : ℤ) else if j.val = 1 then 1 else 0 := by
    intro j
    by_cases hcmp : extMask A β u0.1 ≤ extMask A β u1.1
    · have hxs' : ∀ k : Fin 3, xs k = if k.val = 0 then u0 else if k.val = 1 then u1 else u2 := by
        intro k; dsimp only [xs]; simp [hcmp]
      rw [hxs' j]
      rcases j with ⟨j, hj⟩
      interval_cases j <;> simp [u0, u1, u2, hsum_0, hsum_1, hsum_2]
    · have hxs' : ∀ k : Fin 3, xs k = if k.val = 0 then u1 else if k.val = 1 then u0 else u2 := by
        intro k; dsimp only [xs]; simp [hcmp]
      rw [hxs' j]
      rcases j with ⟨j, hj⟩
      interval_cases j <;> simp [u0, u1, u2, hsum_0, hsum_1, hsum_2]
  have hdisj : ∀ (i : Fin 7) (j : Fin 3), C'.cyc i ≠ (xs j).1 := fun i j heq =>
    (extra_disjoint_cycle h C' (xs j).2 (by
      have hj := hxs_sum j; split_ifs at hj <;> omega) i).1 heq.symm
  have hb0 := extra_single_bounds h hmax hroot (by decide) C' hdeg9 β hmask (xs 0).1 (xs 0).2
    1 (hxs_sum 0) (by omega)
  have hb1 := extra_single_bounds h hmax hroot (by decide) C' hdeg9 β hmask (xs 1).1 (xs 1).2
    1 (hxs_sum 1) (by omega)
  have hb2 := extra_single_bounds h hmax hroot (by decide) C' hdeg9 β hmask (xs 2).1 (xs 2).2
    0 (hxs_sum 2) (by omega)
  have hle01 : extMask A β (xs 0).1 ≤ extMask A β (xs 1).1 := by
    by_cases hcmp : extMask A β u0.1 ≤ extMask A β u1.1
    · have h0 : xs 0 = u0 := by dsimp [xs]; simp [hcmp]
      have h1 : xs 1 = u1 := by dsimp [xs]; simp [hcmp]
      rw [h0, h1]; exact hcmp
    · have h0 : xs 0 = u1 := by dsimp [xs]; simp [hcmp]
      have h1 : xs 1 = u0 := by dsimp [xs]; simp [hcmp]
      rw [h0, h1]; omega
  have hxs_A01 : A (xs 0).1 (xs 1).1 = 1 := by
    by_cases hcmp : extMask A β u0.1 ≤ extMask A β u1.1
    · have h0 : xs 0 = u0 := by dsimp [xs]; simp [hcmp]
      have h1 : xs 1 = u1 := by dsimp [xs]; simp [hcmp]
      rw [h0, h1]; exact hA12
    · have h0 : xs 0 = u1 := by dsimp [xs]; simp [hcmp]
      have h1 : xs 1 = u0 := by dsimp [xs]; simp [hcmp]
      rw [h0, h1, h.symm]; exact hA12
  have hxs_A02 : A (xs 0).1 (xs 2).1 = 0 := by
    by_cases hcmp : extMask A β u0.1 ≤ extMask A β u1.1
    · have h0 : xs 0 = u0 := by dsimp [xs]; simp [hcmp]
      have h2 : xs 2 = u2 := by dsimp [xs]
      rw [h0, h2]; exact hA10
    · have h0 : xs 0 = u1 := by dsimp [xs]; simp [hcmp]
      have h2 : xs 2 = u2 := by dsimp [xs]
      rw [h0, h2]; exact hA20
  have hxs_A12 : A (xs 1).1 (xs 2).1 = 0 := by
    by_cases hcmp : extMask A β u0.1 ≤ extMask A β u1.1
    · have h1 : xs 1 = u1 := by dsimp [xs]; simp [hcmp]
      have h2 : xs 2 = u2 := by dsimp [xs]
      rw [h1, h2]; exact hA20
    · have h1 : xs 1 = u0 := by dsimp [xs]; simp [hcmp]
      have h2 : xs 2 = u2 := by dsimp [xs]
      rw [h1, h2]; exact hA10
  have h01 : interCount14 (extMask A β (xs 0).1) (extMask A β (xs 1).1) ≤ 1 := by
    rw [interCount14_extMask]
    have hne : (xs 0).1 ≠ (xs 1).1 := fun he => absurd (hxs_inj he) (by decide)
    exact_mod_cast (extra_extra_common_le h hroot (xs 0).2 (xs 1).2 hne).1 hxs_A01
  have h02 : interCount14 (extMask A β (xs 0).1) (extMask A β (xs 2).1) + 12 ≤
      bitCount14 (extMask A β (xs 0).1) + bitCount14 (extMask A β (xs 2).1) := by
    rw [interCount14_extMask, bitCount14_extMask, bitCount14_extMask]
    have hne : (xs 0).1 ≠ (xs 2).1 := fun he => absurd (hxs_inj he) (by decide)
    have := (extra_extra_common_le h hroot (xs 0).2 (xs 2).2 hne).2 hxs_A02
    have h0s : (∑ s ∈ S, A (xs 0).1 s) = 1 := hxs_sum 0
    have h2s : (∑ s ∈ S, A (xs 2).1 s) = 0 := hxs_sum 2
    rw [h0s, h2s] at this
    omega
  have h12 : interCount14 (extMask A β (xs 1).1) (extMask A β (xs 2).1) + 12 ≤
      bitCount14 (extMask A β (xs 1).1) + bitCount14 (extMask A β (xs 2).1) := by
    rw [interCount14_extMask, bitCount14_extMask, bitCount14_extMask]
    have hne : (xs 1).1 ≠ (xs 2).1 := fun he => absurd (hxs_inj he) (by decide)
    have := (extra_extra_common_le h hroot (xs 1).2 (xs 2).2 hne).2 hxs_A12
    have h1s : (∑ s ∈ S, A (xs 1).1 s) = 1 := hxs_sum 1
    have h2s : (∑ s ∈ S, A (xs 2).1 s) = 0 := hxs_sum 2
    rw [h1s, h2s] at this
    omega
  have hdegOK := extra_maxColDegOK h hmax hroot hS (by omega) (by decide) C' β hmask xs
    hxs_inj hdisj
  have hdegOK' : maxColDegOK 7 [extMask A β (xs 0).1, extMask A β (xs 1).1, extMask A β (xs 2).1] = true := by
    simpa [List.finRange] using hdegOK
  obtain ⟨aut, haut, ep, hep, M, hMmem, hMeq⟩ := G15.cover
    hb0.1 hb0.2.1 hb0.2.2.1 hb0.2.2.2
    hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2
    hb2.1 hb2.2.1 hb2.2.2.1 hb2.2.2.2
    hle01 h01 h02 h12 hdegOK'
  have hxs_adj : ∀ j₁ j₂ : Fin 3,
      decide (A (xs j₁).1 (xs j₂).1 = 1) =
        (true && decide ((j₁.val = 0 ∧ j₂.val = 1) ∨ (j₁.val = 1 ∧ j₂.val = 0))) := by
    intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂
    · simp [h.loopless]
    · simp [hxs_A01]
    · simp [hxs_A02]
    · rw [h.symm]; simp [hxs_A01]
    · simp [h.loopless]
    · simp [hxs_A12]
    · rw [h.symm]; simp [hxs_A02]
    · rw [h.symm]; simp [hxs_A12]
    · simp [h.loopless]
  have hep_ok : (epList [1, 1, 0]).all (EpOK [1, 1, 0]) = true :=
    List.all_eq_true.mp epList_ok _ (by decide)
  exact close_of_extra_witness h hmax hroot hS hT (by decide) (by omega) (by omega) (by omega)
    true longK15_match (by decide) C' β hmask xs hxs_inj
    (fun j => by have hj := hxs_sum j; split_ifs at hj <;> omega)
    hxs_adj [1, 1, 0] rfl hep_ok
    (fun j₁ j₂ k₁ k₂ heq hk1 hk2 => by
      fin_cases j₁ <;> fin_cases j₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
        simp at heq hk1 hk2 ⊢)
    aut haut ep hep M hMmem (by simpa [List.finRange] using hMeq)

private theorem close_3P1_C7 {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10)
    (hroot : RootedSetup A r S T) (hS : S.card = 10) (hT : T.card = 14)
    {φ : Fin 25 → Fin 10}
    (hL : ProfileLabeling A S 10 [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 7] φ) : False := by
  let C := cycleComponentOfLabeling hL 7 (by omega) (by omega) hok_3P1_C7
  obtain ⟨C', β, hdeg9, hmask⟩ := forced_target_of_cycleCerts h hmax hroot hS hT C
    (by decide) (fun _ hd => Deg10CycleCover.L7.all_certified hd)
  let ψ := equivOfLabeling hL
  let a0 := ψ 0
  let a1 := ψ 1
  let a2 := ψ 2
  have ha_inj : ∀ i j : Fin 3, (ψ ⟨i.val, by omega⟩).1 = (ψ ⟨j.val, by omega⟩).1 → i = j := by
    intro i j hij
    have hv := congrArg Fin.val (ψ.injective (Subtype.ext hij))
    exact Fin.ext (by simpa using hv)
  have hsum_a : ∀ i : Fin 3, (∑ s ∈ S, A (ψ ⟨i.val, by omega⟩).1 s) = 0 := by
    intro i
    rw [← sum_equiv_finset S ψ (fun s => A (ψ ⟨i.val, by omega⟩).1 s)]
    have h0 : ∀ a : Fin 3, ∀ b : Fin 10,
        canonAdj 10 [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 7]
          ⟨a.val, Nat.lt_trans a.isLt (by decide)⟩ b = 0 := by decide
    simp [ψ, adj_equivOfLabeling hL, h0 i]
  have hA_a : ∀ i j : Fin 3, A (ψ ⟨i.val, by omega⟩).1 (ψ ⟨j.val, by omega⟩).1 = 0 := by
    intro i j
    rw [adj_equivOfLabeling hL]
    have h0 : ∀ a b : Fin 3,
        canonAdj 10 [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 7]
          ⟨a.val, Nat.lt_trans a.isLt (by decide)⟩ ⟨b.val, Nat.lt_trans b.isLt (by decide)⟩ = 0 := by
      decide
    exact h0 i j
  let b0 := if extMask A β a0.1 ≤ extMask A β a1.1 then a0 else a1
  let b1 := if extMask A β a0.1 ≤ extMask A β a1.1 then a1 else a0
  let idx0 : Fin 3 :=
    if extMask A β b1.1 ≤ extMask A β a2.1 then (if extMask A β a0.1 ≤ extMask A β a1.1 then 0 else 1)
    else if extMask A β b0.1 ≤ extMask A β a2.1 then (if extMask A β a0.1 ≤ extMask A β a1.1 then 0 else 1)
    else 2
  let idx1 : Fin 3 :=
    if extMask A β b1.1 ≤ extMask A β a2.1 then (if extMask A β a0.1 ≤ extMask A β a1.1 then 1 else 0)
    else if extMask A β b0.1 ≤ extMask A β a2.1 then 2
    else (if extMask A β a0.1 ≤ extMask A β a1.1 then 0 else 1)
  let idx2 : Fin 3 :=
    if extMask A β b1.1 ≤ extMask A β a2.1 then 2
    else (if extMask A β a0.1 ≤ extMask A β a1.1 then 1 else 0)
  let permIdx : Fin 3 → Fin 3 := fun j =>
    if j.val = 0 then idx0 else if j.val = 1 then idx1 else idx2
  have hperm_inj : Function.Injective permIdx := by
    intro j₁ j₂ hj
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp [permIdx, idx0, idx1, idx2] at hj <;>
      split_ifs at hj <;> first | rfl | cases hj
  let aFn : Fin 3 → {u // u ∈ S} := fun i =>
    if i = 0 then a0 else if i = 1 then a1 else a2
  have haFn_eq : ∀ i : Fin 3, aFn i = ψ ⟨i.val, by omega⟩ := fun i => by
    fin_cases i <;> rfl
  let xs : Fin 3 → {u // u ∈ S} := fun j => aFn (permIdx j)
  have hxs_inj : Function.Injective (fun j => (xs j).1) := fun j₁ j₂ hj => by
    have hj' : (ψ ⟨(permIdx j₁).val, by omega⟩).1 = (ψ ⟨(permIdx j₂).val, by omega⟩).1 := by
      simpa [xs, haFn_eq] using hj
    exact hperm_inj (ha_inj _ _ hj')
  have hxs_sum : ∀ j : Fin 3, (∑ s ∈ S, A (xs j).1 s) = 0 := fun j => by
    simpa [xs, haFn_eq] using hsum_a (permIdx j)
  have hxs_A : ∀ j₁ j₂ : Fin 3, A (xs j₁).1 (xs j₂).1 = 0 := fun j₁ j₂ => by
    simpa [xs, haFn_eq] using hA_a (permIdx j₁) (permIdx j₂)
  have hle01 : extMask A β (xs 0).1 ≤ extMask A β (xs 1).1 := by
    dsimp [xs, aFn, permIdx, idx0, idx1, b0, b1]
    split_ifs <;> omega
  have hle12 : extMask A β (xs 1).1 ≤ extMask A β (xs 2).1 := by
    dsimp [xs, aFn, permIdx, idx1, idx2, b0, b1]
    split_ifs <;> omega
  have hdisj : ∀ (i : Fin 7) (j : Fin 3), C'.cyc i ≠ (xs j).1 := fun i j heq =>
    (extra_disjoint_cycle h C' (xs j).2 (by rw [hxs_sum j]; omega) i).1 heq.symm
  have hb0 := extra_single_bounds h hmax hroot (by decide) C' hdeg9 β hmask (xs 0).1 (xs 0).2
    0 (hxs_sum 0) (by omega)
  have hb1 := extra_single_bounds h hmax hroot (by decide) C' hdeg9 β hmask (xs 1).1 (xs 1).2
    0 (hxs_sum 1) (by omega)
  have hb2 := extra_single_bounds h hmax hroot (by decide) C' hdeg9 β hmask (xs 2).1 (xs 2).2
    0 (hxs_sum 2) (by omega)
  have hpair_cap : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
      interCount14 (extMask A β (xs j₁).1) (extMask A β (xs j₂).1) + 13 ≤
        bitCount14 (extMask A β (xs j₁).1) + bitCount14 (extMask A β (xs j₂).1) := by
    intro j₁ j₂ hne
    rw [interCount14_extMask, bitCount14_extMask, bitCount14_extMask]
    have hne' : (xs j₁).1 ≠ (xs j₂).1 := fun he => hne (hxs_inj he)
    have := (extra_extra_common_le h hroot (xs j₁).2 (xs j₂).2 hne').2 (hxs_A j₁ j₂)
    rw [hxs_sum j₁, hxs_sum j₂] at this
    omega
  have hdegOK := extra_maxColDegOK h hmax hroot hS (by omega) (by decide) C' β hmask xs
    hxs_inj hdisj
  have hdegOK' : maxColDegOK 7 [extMask A β (xs 0).1, extMask A β (xs 1).1, extMask A β (xs 2).1] = true := by
    simpa [List.finRange] using hdegOK
  obtain ⟨aut, haut, ep, hep, M, hMmem, hMeq⟩ := G14.cover
    hb0.1 hb0.2.1 hb0.2.2.1 hb0.2.2.2
    hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2
    hb2.1 hb2.2.1 hb2.2.2.1 hb2.2.2.2
    hle01 hle12 (hpair_cap 0 1 (by decide)) (hpair_cap 0 2 (by decide))
    (hpair_cap 1 2 (by decide)) hdegOK'
  have hxs_adj : ∀ j₁ j₂ : Fin 3,
      decide (A (xs j₁).1 (xs j₂).1 = 1) =
        (false && decide ((j₁.val = 0 ∧ j₂.val = 1) ∨ (j₁.val = 1 ∧ j₂.val = 0))) := by
    intro j₁ j₂; simp [hxs_A j₁ j₂]
  have hep_ok : (epList [0, 0, 0]).all (EpOK [0, 0, 0]) = true :=
    List.all_eq_true.mp epList_ok _ (by decide)
  exact close_of_extra_witness h hmax hroot hS hT (by decide) (by omega) (by omega) (by omega)
    false longK14_match (by decide) C' β hmask xs hxs_inj (fun j => by rw [hxs_sum j]; omega) hxs_adj
    [0, 0, 0] rfl hep_ok (fun _ _ _ _ _ _ _ => rfl)
    aut haut ep hep M hMmem (by simpa [List.finRange] using hMeq)

/-! ## Master theorem closing all six long-cycle profiles -/

theorem exclude_six_long_cycles {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10)
    {r : Fin 25} (hr : deg A r = 10)
    {cs : List Comp} {φ : Fin 25 → Fin 10}
    (hcs : cs ∈ sixLongCycleProfiles)
    (hL : ProfileLabeling A (redNeighbors A r) 10 cs φ) : False := by
  obtain ⟨hroot, hS, hT⟩ := rootedSetup_of_deg_ten h hmax hr
  simp only [sixLongCycleProfiles, List.mem_cons, List.not_mem_nil, or_false] at hcs
  rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_3P1_C7 h hmax hroot hS hT hL
  · exact close_pair_C8 h hmax hroot hS hT hL hok_C8_2P1 false rfl longK16_match (by decide)
      hcanon_C8_2P1
      (fun _ _ hm0 hhi0 hlo0 hd0 hm1 hhi1 hlo1 hd1 hle hi hd =>
        G16.cover hm0 hhi0 hlo0 hd0 hm1 hhi1 hlo1 hd1 hle hi hd)
  · exact close_P1_P2_C7 h hmax hroot hS hT hL
  · exact close_P1_C9 h hmax hroot hS hT hL
  · exact close_pair_C8 h hmax hroot hS hT hL hok_C8_P2 true rfl longK17_match (by decide)
      hcanon_C8_P2
      (fun _ _ hm0 hhi0 hlo0 hd0 hm1 hhi1 hlo1 hd1 hle hi hd =>
        G17.cover hm0 hhi0 hlo0 hd0 hm1 hhi1 hlo1 hd1 hle hi hd)
  · exact close_C10 h hmax hroot hS hL

#print axioms exclude_six_long_cycles

end LeapsInBounds.Proofs.BookRamseyDegreeTenCover