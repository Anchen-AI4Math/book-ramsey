module

public import Mathlib.Tactic

@[expose] public section

/-!
# Shared weighted edge-capacity checker (for 112-edge `C₈` and degree-10 long cycles)

This module formalizes the generic edge-state invariant, the one-row and two-row
weighted threshold inequalities, the `O(n)` four-bucket `topSum` bound, and the
soundness of finite deduction + binary edge-split certificates (`CertTree`).

It is shared by both:
* PR #13 (`n = 16`, `s = 8`, fixed degree `9`, 16,113 `C₈` attachment orbits);
* PR #14 (`n = 14`, `s ≤ 10`, variable degrees `d ∈ {7, 8, 9, 10}`, 886
  degree-10 long-cycle attachment orbits).
-/

namespace LeapsInBounds.Proofs.WeightedEdgeCover

open scoped BigOperators

/-! ## Bitmask primitives over `Fin m` -/

/-- Number of set bits of `x` in positions `0 .. m - 1`. -/
def bitCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, x => (if x.testBit m then 1 else 0) + bitCount m x

/-- Sum of `f i` for `i = 0 .. m - 1` by structural recursion. -/
def bitSumNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => f m + bitSumNat f m

/-- Integer sum of `f i` for `i = 0 .. m - 1` by structural recursion. -/
def bitSumInt (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => f m + bitSumInt f m

/-- Clear bit `j` of `x`. -/
def clearBit (x j : ℕ) : ℕ :=
  if x.testBit j then x ^^^ 2 ^ j else x

/-- Set bit `j` of `x`. -/
def setBit (x j : ℕ) : ℕ :=
  x ||| 2 ^ j

theorem testBit_clearBit (x j z : ℕ) :
    (clearBit x j).testBit z = (x.testBit z && decide (j ≠ z)) := by
  unfold clearBit
  by_cases hxj : x.testBit j
  · rw [if_pos hxj, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hjz : j = z
    · subst hjz; simp [hxj]
    · simp [hjz]
  · rw [if_neg hxj]
    by_cases hjz : j = z
    · subst hjz; simp [hxj]
    · simp [hjz]

theorem testBit_setBit (x j z : ℕ) :
    (setBit x j).testBit z = (x.testBit z || decide (j = z)) := by
  unfold setBit
  rw [Nat.testBit_or, Nat.testBit_two_pow]

theorem bitSumNat_eq_sum (f : ℕ → ℕ) (m : ℕ) :
    bitSumNat f m = ∑ i : Fin m, f i.val := by
  induction m with
  | zero => simp [bitSumNat]
  | succ m ih =>
      rw [bitSumNat, ih, Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last, Nat.add_comm]

theorem bitSumInt_eq_sum (f : ℕ → ℤ) (m : ℕ) :
    bitSumInt f m = ∑ i : Fin m, f i.val := by
  induction m with
  | zero => simp [bitSumInt]
  | succ m ih =>
      rw [bitSumInt, ih, Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last]
      ring

theorem bitCount_eq_sum (m x : ℕ) :
    bitCount m x = ∑ i : Fin m, if x.testBit i.val then 1 else 0 := by
  induction m with
  | zero => simp [bitCount]
  | succ m ih =>
      rw [bitCount, ih, Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last]
      omega

theorem bitCount_eq_card (m x : ℕ) :
    bitCount m x = ((Finset.univ : Finset (Fin m)).filter (fun i => x.testBit i.val = true)).card := by
  rw [bitCount_eq_sum, Finset.card_filter]

theorem card_filter_le_bitCount {m x : ℕ} {p : Fin m → Prop} [DecidablePred p]
    (hp : ∀ z : Fin m, p z → x.testBit z.val = true) :
    ((Finset.univ : Finset (Fin m)).filter p).card ≤ bitCount m x := by
  rw [bitCount_eq_card]
  exact Finset.card_le_card (fun z hz => by
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, hp z hz.2⟩)

theorem bitCount_le_card_filter {m x : ℕ} {p : Fin m → Prop} [DecidablePred p]
    (hp : ∀ z : Fin m, x.testBit z.val = true → p z) :
    bitCount m x ≤ ((Finset.univ : Finset (Fin m)).filter p).card := by
  rw [bitCount_eq_card]
  exact Finset.card_le_card (fun z hz => by
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, hp z hz.2⟩)

/-! ## Four-bucket top-k sum for `q(z) ∈ {0, 1, 2, 3, 4}` -/

/-- Count occurrences of values `4, 3, 2, 1` of `q z` over `z < m` with `mask.testBit z`. -/
def bucket4 (mask : ℕ) (q : ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | m + 1 =>
      let (c4, c3, c2, c1) := bucket4 mask q m
      if mask.testBit m then
        match q m with
        | 4 => (c4 + 1, c3, c2, c1)
        | 3 => (c4, c3 + 1, c2, c1)
        | 2 => (c4, c3, c2 + 1, c1)
        | 1 => (c4, c3, c2, c1 + 1)
        | _ => (c4, c3, c2, c1)
      else (c4, c3, c2, c1)

/-- Maximum sum of at most `cap` elements drawn from bucket counts `(c4, c3, c2, c1)`. -/
def take4 (cap : ℕ) (b : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let (c4, c3, c2, c1) := b
  let t4 := min cap c4
  let r4 := cap - t4
  let t3 := min r4 c3
  let r3 := r4 - t3
  let t2 := min r3 c2
  let r2 := r3 - t2
  let t1 := min r2 c1
  4 * t4 + 3 * t3 + 2 * t2 + t1

private lemma bucket4_eq_cards (m mask : ℕ) (q : ℕ → ℕ) :
    bucket4 mask q m =
      (((Finset.univ : Finset (Fin m)).filter (fun z => mask.testBit z.val = true ∧ q z.val = 4)).card,
       ((Finset.univ : Finset (Fin m)).filter (fun z => mask.testBit z.val = true ∧ q z.val = 3)).card,
       ((Finset.univ : Finset (Fin m)).filter (fun z => mask.testBit z.val = true ∧ q z.val = 2)).card,
       ((Finset.univ : Finset (Fin m)).filter (fun z => mask.testBit z.val = true ∧ q z.val = 1)).card) := by
  induction m with
  | zero =>
      simp [bucket4]
  | succ m ih =>
      rw [bucket4, ih]
      have hcard : ∀ k : ℕ,
          ((Finset.univ : Finset (Fin (m + 1))).filter (fun z => mask.testBit z.val = true ∧ q z.val = k)).card =
          ((Finset.univ : Finset (Fin m)).filter (fun z => mask.testBit z.val = true ∧ q z.val = k)).card +
            (if mask.testBit m = true ∧ q m = k then 1 else 0) := by
        intro k
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
        simp [Fin.val_castSucc, Fin.val_last]
      rw [hcard 4, hcard 3, hcard 2, hcard 1]
      by_cases hm : mask.testBit m = true
      · simp only [hm, ↓reduceIte, true_and]
        rcases Nat.lt_trichotomy (q m) 4 with hlt | heq | hgt
        · interval_cases hqm : q m <;> simp
        · simp [heq]
        · have hne4 : q m ≠ 4 := by omega
          have hne3 : q m ≠ 3 := by omega
          have hne2 : q m ≠ 2 := by omega
          have hne1 : q m ≠ 1 := by omega
          rcases hqm : q m with _ | _ | _ | _ | _ | k
          all_goals first | omega | simp
      · simp [hm]

private lemma arith_take4 (x4 x3 x2 x1 c4 c3 c2 c1 cap : ℕ)
    (h4 : x4 ≤ c4) (h3 : x3 ≤ c3) (h2 : x2 ≤ c2) (h1 : x1 ≤ c1)
    (hsum : x4 + x3 + x2 + x1 ≤ cap) :
    4 * x4 + 3 * x3 + 2 * x2 + x1 ≤ take4 cap (c4, c3, c2, c1) := by
  unfold take4
  simp only [min_def]
  split_ifs <;> omega

/-- Any subset `X ⊆ {z : mask.testBit z}` of size at most `cap` has `∑ z ∈ X, q z`
bounded by `take4 cap (bucket4 mask q m)`, whenever `q z ≤ 4` on `X`. -/
theorem sum_subset_q_le_take4 {m mask cap : ℕ} {q : ℕ → ℕ} {X : Finset (Fin m)}
    (hsub : ∀ z ∈ X, mask.testBit z.val = true)
    (hcap : X.card ≤ cap)
    (hle4 : ∀ z ∈ X, q z.val ≤ 4) :
    (∑ z ∈ X, q z.val) ≤ take4 cap (bucket4 mask q m) := by
  rw [bucket4_eq_cards]
  let x4 := (X.filter (fun z => q z.val = 4)).card
  let x3 := (X.filter (fun z => q z.val = 3)).card
  let x2 := (X.filter (fun z => q z.val = 2)).card
  let x1 := (X.filter (fun z => q z.val = 1)).card
  have hc4 : x4 ≤ ((Finset.univ : Finset (Fin m)).filter (fun z => mask.testBit z.val = true ∧ q z.val = 4)).card :=
    Finset.card_le_card (fun z hz => by
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ z, hsub z hz.1, hz.2⟩)
  have hc3 : x3 ≤ ((Finset.univ : Finset (Fin m)).filter (fun z => mask.testBit z.val = true ∧ q z.val = 3)).card :=
    Finset.card_le_card (fun z hz => by
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ z, hsub z hz.1, hz.2⟩)
  have hc2 : x2 ≤ ((Finset.univ : Finset (Fin m)).filter (fun z => mask.testBit z.val = true ∧ q z.val = 2)).card :=
    Finset.card_le_card (fun z hz => by
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ z, hsub z hz.1, hz.2⟩)
  have hc1 : x1 ≤ ((Finset.univ : Finset (Fin m)).filter (fun z => mask.testBit z.val = true ∧ q z.val = 1)).card :=
    Finset.card_le_card (fun z hz => by
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ z, hsub z hz.1, hz.2⟩)
  have hsum_x : x4 + x3 + x2 + x1 ≤ cap := by
    have hpt : ∀ z ∈ X,
        (if q z.val = 4 then 1 else 0) + (if q z.val = 3 then 1 else 0) +
        (if q z.val = 2 then 1 else 0) + (if q z.val = 1 then 1 else 0) ≤ 1 := by
      intro z _; split_ifs <;> omega
    have h1 : x4 + x3 + x2 + x1 =
        ∑ z ∈ X, ((if q z.val = 4 then 1 else 0) + (if q z.val = 3 then 1 else 0) +
          (if q z.val = 2 then 1 else 0) + (if q z.val = 1 then 1 else 0)) := by
      simp only [x4, x3, x2, x1, Finset.card_filter, Finset.sum_add_distrib]
    rw [h1]
    exact le_trans (Finset.sum_le_sum hpt) (by simpa using hcap)
  have hsum_q : (∑ z ∈ X, q z.val) = 4 * x4 + 3 * x3 + 2 * x2 + x1 := by
    have hpt : ∀ z ∈ X, q z.val =
        4 * (if q z.val = 4 then 1 else 0) + 3 * (if q z.val = 3 then 1 else 0) +
        2 * (if q z.val = 2 then 1 else 0) + (if q z.val = 1 then 1 else 0) := by
      intro z hz
      have := hle4 z hz
      interval_cases hqz : q z.val <;> simp
    rw [Finset.sum_congr rfl hpt]
    simp only [x4, x3, x2, x1, Finset.card_filter, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_q]
  exact arith_take4 x4 x3 x2 x1 _ _ _ _ cap hc4 hc3 hc2 hc1 hsum_x

/-! ## Capacity configuration and realized exterior graphs -/

/-- Capacity parameters for an exterior vertex set of size `n` attached to `s` anchor vertices. -/
structure CapConfig (n s : ℕ) where
  M : ℕ → ℕ
  minExtDeg : ℕ
  allowedDeg : ℕ → ℕ → Bool
  U : ℕ → ℕ → ℕ → ℤ
  K : ℕ → ℕ → ℕ → ℕ → Bool → ℤ

/-- An actual degree assignment `d` and symmetric loopless exterior adjacency `adj`
realizing the capacity constraints of `cfg`. -/
structure Realized {n s : ℕ} (cfg : CapConfig n s) (d : Fin n → ℕ)
    (adj : Fin n → Fin n → Bool) : Prop where
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false
  deg_ok : ∀ i : Fin n, cfg.allowedDeg i.val (d i) = true
  ext_nonneg : ∀ i : Fin n, bitCount s (cfg.M i.val) ≤ d i
  ext_ge : ∀ i : Fin n, cfg.minExtDeg ≤ d i - bitCount s (cfg.M i.val)
  ext_card : ∀ i : Fin n,
    (Finset.univ.filter (fun z : Fin n => adj i z = true)).card = d i - bitCount s (cfg.M i.val)
  mixed_cap : ∀ i : Fin n, ∀ a : Fin s,
    ((Finset.univ.filter (fun z : Fin n => adj i z = true ∧ (cfg.M z.val).testBit a.val = true)).card : ℤ) ≤
      cfg.U i.val (d i) a.val
  pair_cap : ∀ i j : Fin n, i ≠ j →
    ((Finset.univ.filter (fun z : Fin n => adj i z = true ∧ adj j z = true)).card : ℤ) ≤
      cfg.K i.val j.val (d i) (d j) (adj i j)

/-! ## Weighted cost and capacity helpers -/

/-- Weight cost `c(z) = |M_z ∩ w|` for anchor weight mask `w`. -/
def costOf {n s : ℕ} (cfg : CapConfig n s) (w z : ℕ) : ℕ :=
  bitCount s (cfg.M z &&& w)

/-- Weighted capacity upper bound `B_i(d) = ∑_{a ∈ w} U_i(d, a)`. -/
def upperOf {n s : ℕ} (cfg : CapConfig n s) (i d w : ℕ) : ℤ :=
  bitSumInt (fun a => if w.testBit a then cfg.U i d a else 0) s

lemma costOf_sum_le_upperOf {n s : ℕ} {cfg : CapConfig n s} {dFun : Fin n → ℕ}
    {adj : Fin n → Fin n → Bool} (hR : Realized cfg dFun adj) (i : Fin n) (w : ℕ) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n => adj i z = true), (costOf cfg w z.val : ℤ)) ≤
      upperOf cfg i (dFun i) w := by
  let R := Finset.univ.filter (fun z : Fin n => adj i z = true)
  have hpt : ∀ z : Fin n, (costOf cfg w z.val : ℤ) =
      ∑ a : Fin s, if w.testBit a.val = true then
        (if (cfg.M z.val).testBit a.val = true then (1 : ℤ) else 0) else 0 := by
    intro z
    unfold costOf
    rw [bitCount_eq_sum]
    push_cast
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Nat.testBit_and]
    by_cases hw : w.testBit a.val = true <;> by_cases hm : (cfg.M z.val).testBit a.val = true <;>
      simp [hw, hm]
  rw [Finset.sum_congr rfl (fun z _ => hpt z), Finset.sum_comm]
  unfold upperOf
  rw [bitSumInt_eq_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  by_cases hw : w.testBit a.val = true
  · simp only [hw, ↓reduceIte]
    have hcard : (∑ z ∈ R, if (cfg.M z.val).testBit a.val = true then (1 : ℤ) else 0) =
        ((Finset.univ.filter (fun z : Fin n => adj i z = true ∧ (cfg.M z.val).testBit a.val = true)).card : ℤ) := by
      rw [Finset.card_filter, Finset.sum_filter]
      push_cast
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases hadj : adj i z = true <;> simp [hadj]
    rw [hcard]
    exact hR.mixed_cap i a
  · simp [hw]

/-! ## Single-vertex and two-vertex rejection checks -/

/-- Single-vertex refutation check (`useCard = true` for cardinality/cap<0, `false` for weighted threshold). -/
def oneBad {n s : ℕ} (cfg : CapConfig n s) (i d a f w : ℕ) (useCard : Bool) : Bool :=
  let m := bitCount s (cfg.M i)
  if d < m then true
  else
    let k := d - m
    if useCard then
      decide (k < cfg.minExtDeg) ||
        decide (k < bitCount n f) ||
        decide (bitCount n a < k) ||
        (List.range n).any (fun z => f.testBit z && !a.testBit z) ||
        (List.range s).any (fun x => decide (cfg.U i d x < 0))
    else
      if k < bitCount n f then false
      else
        let need := k - bitCount n f
        let fixed := bitSumNat (fun z => if f.testBit z then costOf cfg w z else 0) n
        let up := upperOf cfg i d w
        (List.range 5).any fun h =>
          let pool := bitSumNat (fun z =>
            if a.testBit z && !f.testBit z then h - min h (costOf cfg w z) else 0) n
          decide (up < (fixed : ℤ) + (need : ℤ) * (h : ℤ) - (pool : ℤ))

/-- Soundness of `oneBad`. -/
theorem oneBad_sound {n s : ℕ} {cfg : CapConfig n s} {dFun : Fin n → ℕ}
    {adj : Fin n → Fin n → Bool} (hR : Realized cfg dFun adj)
    (i : Fin n) {a f w : ℕ} {useCard : Bool}
    (ha : ∀ z : Fin n, adj i z = true → a.testBit z.val = true)
    (hf : ∀ z : Fin n, f.testBit z.val = true → adj i z = true)
    (hbad : oneBad cfg i.val (dFun i) a f w useCard = true) : False := by
  have hm := hR.ext_nonneg i
  have hge := hR.ext_ge i
  have hcard := hR.ext_card i
  let R := Finset.univ.filter (fun z : Fin n => adj i z = true)
  let Fset := Finset.univ.filter (fun z : Fin n => f.testBit z.val = true)
  have hFR : Fset ⊆ R := fun z hz => by
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, hf z hz.2⟩
  have hFcard : Fset.card = bitCount n f := (bitCount_eq_card n f).symm
  have hF_le_R : bitCount n f ≤ dFun i - bitCount s (cfg.M i.val) := by
    rw [← hcard, ← hFcard]
    exact Finset.card_le_card hFR
  have hR_le_A : dFun i - bitCount s (cfg.M i.val) ≤ bitCount n a := by
    rw [← hcard]
    exact card_filter_le_bitCount ha
  unfold oneBad at hbad
  rw [if_neg (by omega)] at hbad
  dsimp only at hbad
  by_cases hcardMode : useCard = true
  · rw [if_pos hcardMode] at hbad
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hbad
    rcases hbad with (((h1 | h2) | h3) | ⟨z, hzn, hfz⟩) | ⟨x, hx, hneg⟩
    · omega
    · omega
    · omega
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfz
      have haz := ha ⟨z, hzn⟩ (hf ⟨z, hzn⟩ hfz.1)
      rw [haz] at hfz
      cases hfz.2
    · have hU := hR.mixed_cap i ⟨x, hx⟩
      dsimp only at hU
      have h0 : (0 : ℤ) ≤ ((Finset.univ.filter (fun z : Fin n =>
          adj i z = true ∧ (cfg.M z.val).testBit x = true)).card : ℤ) :=
        Int.natCast_nonneg _
      omega
  · rw [if_neg hcardMode] at hbad
    have hnot : ¬ dFun i - bitCount s (cfg.M i.val) < bitCount n f := by omega
    rw [if_neg hnot] at hbad
    rw [List.any_eq_true] at hbad
    obtain ⟨h, _, hh⟩ := hbad
    rw [decide_eq_true_eq] at hh
    let Pset := R \ Fset
    have hP_card : Pset.card = dFun i - bitCount s (cfg.M i.val) - bitCount n f := by
      have := Finset.card_sdiff_of_subset hFR
      rw [hcard, hFcard] at this
      exact this
    have hsum_R : (∑ z ∈ R, (costOf cfg w z.val : ℤ)) =
        (∑ z ∈ Fset, (costOf cfg w z.val : ℤ)) + ∑ z ∈ Pset, (costOf cfg w z.val : ℤ) := by
      have hdisj : Disjoint Fset Pset := disjoint_sdiff_self_right
      have hunion : Fset ∪ Pset = R := Finset.union_sdiff_of_subset hFR
      rw [← hunion, Finset.sum_union hdisj]
    have hF_sum : (∑ z ∈ Fset, (costOf cfg w z.val : ℤ)) =
        (bitSumNat (fun z => if f.testBit z then costOf cfg w z else 0) n : ℤ) := by
      rw [bitSumNat_eq_sum]
      push_cast
      rw [Finset.sum_filter]
    have hP_pt : ∀ z ∈ Pset, (h : ℤ) - ((h - min h (costOf cfg w z.val) : ℕ) : ℤ) ≤
        (costOf cfg w z.val : ℤ) := by
      intro z _
      rcases le_or_gt h (costOf cfg w z.val) with hle | hgt
      · have hm' : min h (costOf cfg w z.val) = h := min_eq_left hle
        rw [hm']; simp; omega
      · have hm' : min h (costOf cfg w z.val) = costOf cfg w z.val := min_eq_right (le_of_lt hgt)
        rw [hm']; omega
    have hP_sum : (Pset.card : ℤ) * (h : ℤ) -
        (∑ z ∈ Pset, ((h - min h (costOf cfg w z.val) : ℕ) : ℤ)) ≤
        ∑ z ∈ Pset, (costOf cfg w z.val : ℤ) := by
      have h1 : (Pset.card : ℤ) * (h : ℤ) -
          (∑ z ∈ Pset, ((h - min h (costOf cfg w z.val) : ℕ) : ℤ)) =
          ∑ z ∈ Pset, ((h : ℤ) - ((h - min h (costOf cfg w z.val) : ℕ) : ℤ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [h1]
      exact Finset.sum_le_sum hP_pt
    have hP_pool : (∑ z ∈ Pset, ((h - min h (costOf cfg w z.val) : ℕ) : ℤ)) ≤
        (bitSumNat (fun z => if a.testBit z && !f.testBit z then h - min h (costOf cfg w z) else 0) n : ℤ) := by
      rw [bitSumNat_eq_sum]
      push_cast
      have hsubP : Pset ⊆ Finset.univ.filter (fun z : Fin n => a.testBit z.val = true ∧ f.testBit z.val = false) := by
        intro z hz
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hz
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ z, ha z hz.1.2, by
          by_cases hfz : f.testBit z.val = true
          · exact absurd ⟨Finset.mem_univ z, hfz⟩ hz.2
          · exact Bool.eq_false_iff.mpr hfz⟩
      have hle : (∑ z ∈ Pset, ((h - min h (costOf cfg w z.val) : ℕ) : ℤ)) ≤
          ∑ z ∈ Finset.univ.filter (fun z : Fin n => a.testBit z.val = true ∧ f.testBit z.val = false),
            ((h - min h (costOf cfg w z.val) : ℕ) : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubP (fun _ _ _ => Int.natCast_nonneg _)
      refine le_trans hle (le_of_eq ?_)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases haz : a.testBit z.val = true <;> by_cases hfz : f.testBit z.val = true <;>
        simp [haz, hfz]
    have hup := costOf_sum_le_upperOf hR i w
    rw [hsum_R, hF_sum] at hup
    rw [hP_card] at hP_sum
    linarith

/-! ## Pair refutation check -/

/-- Two-vertex refutation check for pair `(i, j)` with degrees `(d, f_d)` and color `e`. -/
def pairBad {n s : ℕ} (cfg : CapConfig n s) (i j d f_d : ℕ) (e : Bool)
    (Ai Aj Fi Fj w : ℕ) (useCard : Bool) : Bool :=
  let mi := bitCount s (cfg.M i)
  let mj := bitCount s (cfg.M j)
  let eInt : ℕ := if e then 1 else 0
  if d < mi + eInt || f_d < mj + eInt then true
  else
    let k := d - (mi + eInt)
    let l := f_d - (mj + eInt)
    let capZ := cfg.K i j d f_d e
    let a := clearBit Ai j
    let b := clearBit Aj i
    let p := clearBit Fi j
    let q := clearBit Fj i
    if useCard then
      decide (capZ < 0) ||
        decide (bitCount n a < k) || decide (bitCount n b < l) ||
        decide ((bitCount n (a ||| b) : ℤ) + capZ < (k + l : ℤ)) ||
        decide (capZ < (bitCount n (p &&& q) : ℤ))
    else
      if capZ < 0 then false
      else
        let cap := capZ.toNat
        let fixed : ℤ := if e then ((costOf cfg w i + costOf cfg w j : ℕ) : ℤ) else 0
        let up := upperOf cfg i d w + upperOf cfg j f_d w
        (List.range 5).any fun h =>
          let qFn := fun z => h - min h (costOf cfg w z)
          let unionSum := bitSumNat (fun z => if (a ||| b).testBit z then qFn z else 0) n
          let extraSum := take4 cap (bucket4 (a &&& b) qFn n)
          decide (up < fixed + ((k + l : ℕ) : ℤ) * (h : ℤ) - (unionSum : ℤ) - (extraSum : ℤ))

/-- Soundness of `pairBad`. -/
theorem pairBad_sound {n s : ℕ} {cfg : CapConfig n s} {dFun : Fin n → ℕ}
    {adj : Fin n → Fin n → Bool} (hR : Realized cfg dFun adj)
    {i j : Fin n} (hij : i ≠ j) {Ai Aj Fi Fj w : ℕ} {useCard : Bool}
    (haI : ∀ z : Fin n, adj i z = true → Ai.testBit z.val = true)
    (haJ : ∀ z : Fin n, adj j z = true → Aj.testBit z.val = true)
    (hfI : ∀ z : Fin n, Fi.testBit z.val = true → adj i z = true)
    (hfJ : ∀ z : Fin n, Fj.testBit z.val = true → adj j z = true)
    (hbad : pairBad cfg i.val j.val (dFun i) (dFun j) (adj i j) Ai Aj Fi Fj w useCard = true) :
    False := by
  have hmI := hR.ext_nonneg i
  have hmJ := hR.ext_nonneg j
  have hgeI := hR.ext_ge i
  have hgeJ := hR.ext_ge j
  have hcardI := hR.ext_card i
  have hcardJ := hR.ext_card j
  have hpair := hR.pair_cap i j hij
  let Ri := Finset.univ.filter (fun z : Fin n => adj i z = true)
  let Rj := Finset.univ.filter (fun z : Fin n => adj j z = true)
  let Ri' := Ri.erase j
  let Rj' := Rj.erase i
  have hij_symm : adj i j = adj j i := hR.symm i j
  have hRi'_card : Ri'.card = dFun i - (bitCount s (cfg.M i.val) + if adj i j = true then 1 else 0) := by
    by_cases he : adj i j = true
    · have hjR : j ∈ Ri := by simp [Ri, he]
      have := Finset.card_erase_of_mem hjR
      rw [hcardI] at this
      simp [Ri', he]; omega
    · have hjR : j ∉ Ri := by simp [Ri, he]
      dsimp only [Ri']
      rw [Finset.erase_eq_of_notMem hjR, hcardI]
      simp [he]
  have hRj'_card : Rj'.card = dFun j - (bitCount s (cfg.M j.val) + if adj i j = true then 1 else 0) := by
    by_cases he : adj i j = true
    · have he' : adj j i = true := hij_symm ▸ he
      have hiR : i ∈ Rj := by simp [Rj, he']
      have := Finset.card_erase_of_mem hiR
      rw [hcardJ] at this
      simp [Rj', he]; omega
    · have he' : adj j i = false := by
        cases hji : adj j i <;> [rfl; exact absurd (hij_symm.trans hji) he]
      have hiR : i ∉ Rj := by simp [Rj, he']
      dsimp only [Rj']
      rw [Finset.erase_eq_of_notMem hiR, hcardJ]
      simp [he]
  have hnot_cond : ¬ (dFun i < bitCount s (cfg.M i.val) + (if adj i j = true then 1 else 0) ||
      dFun j < bitCount s (cfg.M j.val) + (if adj i j = true then 1 else 0)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    by_cases he : adj i j = true
    · have hjR : j ∈ Ri := by simp [Ri, he]
      have hiR : i ∈ Rj := by simp [Rj, hij_symm ▸ he]
      have hposI : 0 < Ri.card := Finset.card_pos.mpr ⟨j, hjR⟩
      have hposJ : 0 < Rj.card := Finset.card_pos.mpr ⟨i, hiR⟩
      rw [hcardI] at hposI; rw [hcardJ] at hposJ
      simp [he]; omega
    · simp [he]; omega
  unfold pairBad at hbad
  rw [if_neg hnot_cond] at hbad
  dsimp only at hbad
  let a := clearBit Ai j.val
  let b := clearBit Aj i.val
  let p := clearBit Fi j.val
  let q := clearBit Fj i.val
  have ha_sub : ∀ z : Fin n, z ∈ Ri' → a.testBit z.val = true := by
    intro z hz
    rw [Finset.mem_erase, Finset.mem_filter] at hz
    rw [testBit_clearBit, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨haI z hz.2.2, fun he => hz.1 (Fin.ext he.symm)⟩
  have hb_sub : ∀ z : Fin n, z ∈ Rj' → b.testBit z.val = true := by
    intro z hz
    rw [Finset.mem_erase, Finset.mem_filter] at hz
    rw [testBit_clearBit, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨haJ z hz.2.2, fun he => hz.1 (Fin.ext he.symm)⟩
  have hp_sub : ∀ z : Fin n, p.testBit z.val = true → z ∈ Ri' := by
    intro z hz
    rw [testBit_clearBit, Bool.and_eq_true, decide_eq_true_eq] at hz
    rw [Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun he => hz.2 (congrArg Fin.val he).symm, Finset.mem_univ z, hfI z hz.1⟩
  have hq_sub : ∀ z : Fin n, q.testBit z.val = true → z ∈ Rj' := by
    intro z hz
    rw [testBit_clearBit, Bool.and_eq_true, decide_eq_true_eq] at hz
    rw [Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun he => hz.2 (congrArg Fin.val he).symm, Finset.mem_univ z, hfJ z hz.1⟩
  have hInter_eq : Ri' ∩ Rj' = Finset.univ.filter (fun z : Fin n => adj i z = true ∧ adj j z = true) := by
    ext z
    simp only [Ri', Rj', Ri, Rj, Finset.mem_inter, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hiz⟩, ⟨_, hjz⟩⟩; exact ⟨hiz, hjz⟩
    · rintro ⟨hiz, hjz⟩
      refine ⟨⟨fun hzj => ?_, hiz⟩, ⟨fun hzi => ?_, hjz⟩⟩
      · subst hzj; rw [hR.loopless] at hjz; cases hjz
      · subst hzi; rw [hR.loopless] at hiz; cases hiz
  have hInter_le_cap : ((Ri' ∩ Rj').card : ℤ) ≤ cfg.K i.val j.val (dFun i) (dFun j) (adj i j) := by
    rw [hInter_eq]; exact hpair
  have ha_card : Ri'.card ≤ bitCount n a := by
    rw [bitCount_eq_card]
    exact Finset.card_le_card (fun z hz => by simp [ha_sub z hz])
  have hb_card : Rj'.card ≤ bitCount n b := by
    rw [bitCount_eq_card]
    exact Finset.card_le_card (fun z hz => by simp [hb_sub z hz])
  have hunion_card : (Ri' ∪ Rj').card ≤ bitCount n (a ||| b) := by
    rw [bitCount_eq_card]
    refine Finset.card_le_card (fun z hz => ?_)
    rw [Finset.mem_filter, Nat.testBit_or, Bool.or_eq_true]
    rw [Finset.mem_union] at hz
    rcases hz with hzi | hzj
    · exact ⟨Finset.mem_univ z, Or.inl (ha_sub z hzi)⟩
    · exact ⟨Finset.mem_univ z, Or.inr (hb_sub z hzj)⟩
  have hpq_card : bitCount n (p &&& q) ≤ (Ri' ∩ Rj').card := by
    rw [bitCount_eq_card]
    refine Finset.card_le_card (fun z hz => ?_)
    rw [Finset.mem_filter, Nat.testBit_and, Bool.and_eq_true] at hz
    exact Finset.mem_inter.mpr ⟨hp_sub z hz.2.1, hq_sub z hz.2.2⟩
  by_cases hcardMode : useCard = true
  · rw [if_pos hcardMode] at hbad
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    dsimp only [a, b, p, q] at ha_card hb_card hunion_card hpq_card
    have hcard_ui := Finset.card_union_add_card_inter Ri' Rj'
    rcases hbad with (((h3 | h4) | h5) | h6) | h7 <;> omega
  · rw [if_neg hcardMode] at hbad
    by_cases hcapneg : cfg.K i.val j.val (dFun i) (dFun j) (adj i j) < 0
    · rw [if_pos hcapneg] at hbad; cases hbad
    · rw [if_neg hcapneg] at hbad
      rw [List.any_eq_true] at hbad
      obtain ⟨h, hh5, hh⟩ := hbad
      rw [List.mem_range] at hh5
      rw [decide_eq_true_eq] at hh
      let cap := (cfg.K i.val j.val (dFun i) (dFun j) (adj i j)).toNat
      have hcap_eq : (cap : ℤ) = cfg.K i.val j.val (dFun i) (dFun j) (adj i j) :=
        Int.toNat_of_nonneg (by omega)
      let qFn : ℕ → ℕ := fun z => h - min h (costOf cfg w z)
      have hq_le4 : ∀ z, qFn z ≤ 4 := fun z => by dsimp [qFn]; omega
      have hq_pt : ∀ z : Fin n, (h : ℤ) - (qFn z.val : ℤ) ≤ (costOf cfg w z.val : ℤ) := by
        intro z; dsimp [qFn]
        rcases le_or_gt h (costOf cfg w z.val) with hle | hgt
        · rw [min_eq_left hle]; simp; omega
        · rw [min_eq_right (le_of_lt hgt)]; omega
      have hsumI : (Ri'.card : ℤ) * (h : ℤ) - ∑ z ∈ Ri', (qFn z.val : ℤ) ≤
          ∑ z ∈ Ri', (costOf cfg w z.val : ℤ) := by
        have h1 : (Ri'.card : ℤ) * (h : ℤ) - ∑ z ∈ Ri', (qFn z.val : ℤ) =
            ∑ z ∈ Ri', ((h : ℤ) - (qFn z.val : ℤ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [h1]; exact Finset.sum_le_sum (fun z _ => hq_pt z)
      have hsumJ : (Rj'.card : ℤ) * (h : ℤ) - ∑ z ∈ Rj', (qFn z.val : ℤ) ≤
          ∑ z ∈ Rj', (costOf cfg w z.val : ℤ) := by
        have h1 : (Rj'.card : ℤ) * (h : ℤ) - ∑ z ∈ Rj', (qFn z.val : ℤ) =
            ∑ z ∈ Rj', ((h : ℤ) - (qFn z.val : ℤ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [h1]; exact Finset.sum_le_sum (fun z _ => hq_pt z)
      have hsplitI : (∑ z ∈ Ri, (costOf cfg w z.val : ℤ)) =
          (if adj i j = true then (costOf cfg w j.val : ℤ) else 0) +
            ∑ z ∈ Ri', (costOf cfg w z.val : ℤ) := by
        by_cases he : adj i j = true
        · have hjR : j ∈ Ri := by simp [Ri, he]
          rw [if_pos he]
          exact (Finset.add_sum_erase Ri (fun z => (costOf cfg w z.val : ℤ)) hjR).symm
        · have hjR : j ∉ Ri := by simp [Ri, he]
          dsimp only [Ri']
          rw [if_neg he, zero_add, Finset.erase_eq_of_notMem hjR]
      have hsplitJ : (∑ z ∈ Rj, (costOf cfg w z.val : ℤ)) =
          (if adj i j = true then (costOf cfg w i.val : ℤ) else 0) +
            ∑ z ∈ Rj', (costOf cfg w z.val : ℤ) := by
        by_cases he : adj i j = true
        · have hiR : i ∈ Rj := by simp [Rj, hij_symm ▸ he]
          rw [if_pos he]
          exact (Finset.add_sum_erase Rj (fun z => (costOf cfg w z.val : ℤ)) hiR).symm
        · have he' : adj j i = false := by
            cases hji : adj j i <;> [rfl; exact absurd (hij_symm.trans hji) he]
          have hiR : i ∉ Rj := by simp [Rj, he']
          dsimp only [Rj']
          rw [if_neg he, zero_add, Finset.erase_eq_of_notMem hiR]
      have hq_ui : (∑ z ∈ Ri', (qFn z.val : ℤ)) + ∑ z ∈ Rj', (qFn z.val : ℤ) =
          (∑ z ∈ Ri' ∪ Rj', (qFn z.val : ℤ)) + ∑ z ∈ Ri' ∩ Rj', (qFn z.val : ℤ) := by
        exact_mod_cast (Finset.sum_union_inter (s₁ := Ri') (s₂ := Rj') (f := fun z => qFn z.val)).symm
      have hq_union_le : (∑ z ∈ Ri' ∪ Rj', (qFn z.val : ℤ)) ≤
          (bitSumNat (fun z => if (a ||| b).testBit z then qFn z else 0) n : ℤ) := by
        rw [bitSumNat_eq_sum]
        push_cast
        have hsubU : Ri' ∪ Rj' ⊆ Finset.univ.filter (fun z : Fin n => (a ||| b).testBit z.val = true) := by
          intro z hz
          rw [Finset.mem_filter, Nat.testBit_or, Bool.or_eq_true]
          rw [Finset.mem_union] at hz
          rcases hz with hzi | hzj
          · exact ⟨Finset.mem_univ z, Or.inl (ha_sub z hzi)⟩
          · exact ⟨Finset.mem_univ z, Or.inr (hb_sub z hzj)⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : Fin n => (qFn z.val : ℤ))
          hsubU (fun _ _ _ => Int.natCast_nonneg _)
        refine le_trans hle (le_of_eq ?_)
        rw [Finset.sum_filter]
      have hq_inter_le : (∑ z ∈ Ri' ∩ Rj', (qFn z.val : ℤ)) ≤
          (take4 cap (bucket4 (a &&& b) qFn n) : ℤ) := by
        exact_mod_cast sum_subset_q_le_take4
          (fun z hz => by
            rw [Finset.mem_inter] at hz
            rw [Nat.testBit_and, Bool.and_eq_true]
            exact ⟨ha_sub z hz.1, hb_sub z hz.2⟩)
          (by omega)
          (fun z _ => hq_le4 z.val)
      have hupI := costOf_sum_le_upperOf hR i w
      have hupJ := costOf_sum_le_upperOf hR j w
      rw [hsplitI] at hupI
      rw [hsplitJ] at hupJ
      dsimp only [a, b, cap, qFn] at hsumI hsumJ hq_ui hq_union_le hq_inter_le
      have hkl : ((dFun i - (bitCount s (cfg.M i.val) + if adj i j = true then 1 else 0) +
          (dFun j - (bitCount s (cfg.M j.val) + if adj i j = true then 1 else 0)) : ℕ) : ℤ) =
          (Ri'.card : ℤ) + (Rj'.card : ℤ) := by
        rw [← hRi'_card, ← hRj'_card]
        push_cast
        rfl
      rw [hkl, add_mul] at hh
      by_cases he : adj i j = true
      · simp only [he, ↓reduceIte, Nat.cast_add] at hh hupI hupJ hq_inter_le
        linarith
      · have hfalse : adj i j = false := Bool.eq_false_iff.mpr he
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hh hupI hupJ hq_inter_le
        linarith

/-! ## Edge-state machine and certificate trees -/

/-- Edge state over `n` exterior vertices. -/
structure State (n : ℕ) where
  A : List ℕ
  F : List ℕ
  D : List ℕ

/-- Invariant: `st` has length `n` arrays and contains the actual `(d, adj)`. -/
structure StateValid {n s : ℕ} (cfg : CapConfig n s) (st : State n)
    (dFun : Fin n → ℕ) (adj : Fin n → Fin n → Bool) : Prop where
  lenA : st.A.length = n
  lenF : st.F.length = n
  lenD : st.D.length = n
  deg_mem : ∀ i : Fin n, (st.D.getD i.val 0).testBit (dFun i) = true
  adj_le_A : ∀ i j : Fin n, adj i j = true → (st.A.getD i.val 0).testBit j.val = true
  F_le_adj : ∀ i j : Fin n, (st.F.getD i.val 0).testBit j.val = true → adj i j = true

private lemma getD_set_eq {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (x d : α) :
    (l.set i x).getD i d = x := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
      cases i with
      | zero => simp [List.set]
      | succ i =>
          simp only [List.set, List.getD_cons_succ]
          exact ih (Nat.lt_of_succ_lt_succ hi)

private lemma getD_set_ne {α : Type*} (l : List α) {i k : ℕ} (hne : i ≠ k) (x d : α) :
    (l.set i x).getD k d = l.getD k d := by
  induction l generalizing i k with
  | nil => simp [List.set]
  | cons a l ih =>
      cases i with
      | zero =>
          cases k with
          | zero => exact absurd rfl hne
          | succ k => simp [List.set]
      | succ i =>
          cases k with
          | zero => simp [List.set]
          | succ k =>
              simp only [List.set, List.getD_cons_succ]
              exact ih (fun h => hne (congrArg Nat.succ h))

/-- Fix edge `(i, j)` to `e` (`true` = red, `false` = blue) in `st`. -/
def fixEdge {n : ℕ} (st : State n) (i j : ℕ) (e : Bool) : State n :=
  if e then
    { st with
      F := (st.F.set i (setBit (st.F.getD i 0) j)).set j (setBit (st.F.getD j 0) i) }
  else
    { st with
      A := (st.A.set i (clearBit (st.A.getD i 0) j)).set j (clearBit (st.A.getD j 0) i) }

theorem fixEdge_valid {n s : ℕ} {cfg : CapConfig n s} {st : State n}
    {dFun : Fin n → ℕ} {adj : Fin n → Fin n → Bool}
    (hR : Realized cfg dFun adj) (hV : StateValid cfg st dFun adj)
    {i j : Fin n} (hij : i ≠ j) (he : adj i j = e) :
    StateValid cfg (fixEdge st i.val j.val e) dFun adj := by
  have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  cases e
  · -- `e = false`
    unfold fixEdge
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp [hV.lenA], hV.lenF, hV.lenD, hV.deg_mem, ?_, hV.F_le_adj⟩
    intro u v huv
    by_cases hvi : u = j
    · rw [hvi, getD_set_eq _ (by simp [hV.lenA])]
      rw [testBit_clearBit, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, fun heq => ?_⟩
      · rw [hvi] at huv
        exact hV.adj_le_A j v huv
      · have hv_eq : v = i := Fin.ext heq.symm
        rw [hvi, hv_eq, hR.symm j i, he] at huv
        cases huv
    · have hne_uj : u.val ≠ j.val := fun h => hvi (Fin.ext h)
      rw [getD_set_ne _ hne_uj.symm]
      by_cases hui : u = i
      · rw [hui, getD_set_eq _ (by rw [hV.lenA]; exact i.isLt)]
        rw [testBit_clearBit, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by rw [hui] at huv; exact hV.adj_le_A i v huv, fun heq => ?_⟩
        have hv_eq : v = j := Fin.ext heq.symm
        rw [hui, hv_eq, he] at huv
        cases huv
      · have hne_ui : u.val ≠ i.val := fun h => hui (Fin.ext h)
        rw [getD_set_ne _ hne_ui.symm]
        exact hV.adj_le_A u v huv
  · -- `e = true`
    unfold fixEdge
    simp only [↓reduceIte]
    refine ⟨hV.lenA, by simp [hV.lenF], hV.lenD, hV.deg_mem, hV.adj_le_A, ?_⟩
    intro u v huv
    by_cases huj : u = j
    · rw [huj, getD_set_eq _ (by simp [hV.lenF])] at huv
      rw [testBit_setBit, Bool.or_eq_true, decide_eq_true_eq] at huv
      rcases huv with h0 | h1
      · rw [huj]
        exact hV.F_le_adj j v h0
      · have hv_eq : v = i := Fin.ext h1.symm
        rw [huj, hv_eq, hR.symm j i]
        exact he
    · have hne_uj : u.val ≠ j.val := fun h => huj (Fin.ext h)
      rw [getD_set_ne _ hne_uj.symm] at huv
      by_cases hui : u = i
      · rw [hui, getD_set_eq _ (by rw [hV.lenF]; exact i.isLt)] at huv
        rw [testBit_setBit, Bool.or_eq_true, decide_eq_true_eq] at huv
        rcases huv with h0 | h1
        · rw [hui]; exact hV.F_le_adj i v h0
        · have hv_eq : v = j := Fin.ext h1.symm
          rw [hui, hv_eq]; exact he
      · have hne_ui : u.val ≠ i.val := fun h => hui (Fin.ext h)
        rw [getD_set_ne _ hne_ui.symm] at huv
        exact hV.F_le_adj u v huv

/-- Whether edge color `e` between `i` and `j` is still possible in `st`. -/
def possible {n : ℕ} (st : State n) (i j : ℕ) (e : Bool) : Bool :=
  if e then (st.A.getD i 0).testBit j else !(st.F.getD i 0).testBit j

theorem possible_of_valid {n s : ℕ} {cfg : CapConfig n s} {st : State n}
    {dFun : Fin n → ℕ} {adj : Fin n → Fin n → Bool}
    (hV : StateValid cfg st dFun adj) (i j : Fin n) :
    possible st i.val j.val (adj i j) = true := by
  unfold possible
  cases hadj : adj i j
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
    by_contra hF
    have h1 := Bool.eq_true_of_not_eq_false hF
    have := hV.F_le_adj i j h1
    rw [hadj] at this
    cases this
  · simp only [↓reduceIte]
    exact hV.adj_le_A i j hadj

/-- Deduction step in a weighted edge-capacity certificate. -/
inductive Event where
  /-- Eliminate degree `d` at vertex `i` unconditionally using `oneBad`. -/
  | killDeg (i d w : ℕ) (useCard : Bool)
  /-- Refine `(D[i], D[j], possible(i, j))` to `(diMask, djMask, esMask)` using witnesses `(d, f, e, kind, w, useCard)`. -/
  | pairStep (i j diMask djMask esMask : ℕ)
      (witnesses : List (ℕ × ℕ × Bool × ℕ × ℕ × Bool))
  deriving Repr, DecidableEq

/-- Binary branch + deduction certificate tree. -/
inductive CertTree where
  | leaf
  | step (ev : Event) (next : CertTree)
  | branch (i j : ℕ) (blue red : CertTree)
  deriving Repr, DecidableEq

/-- Check a single pair-step witness `(d, f, e, kind, w, useCard)` (`kind`: `0` = pair, `1` = vertex `i`, `2` = vertex `j`). -/
def checkPairWitness {n s : ℕ} (cfg : CapConfig n s) (st : State n)
    (i j d f : ℕ) (e : Bool) (kind w : ℕ) (useCard : Bool) : Bool :=
  match kind with
  | 0 => pairBad cfg i j d f e (st.A.getD i 0) (st.A.getD j 0) (st.F.getD i 0) (st.F.getD j 0) w useCard
  | 1 =>
      let Ai := if e then st.A.getD i 0 else clearBit (st.A.getD i 0) j
      let Fi := if e then setBit (st.F.getD i 0) j else st.F.getD i 0
      oneBad cfg i d Ai Fi w useCard
  | 2 =>
      let Aj := if e then st.A.getD j 0 else clearBit (st.A.getD j 0) i
      let Fj := if e then setBit (st.F.getD j 0) i else st.F.getD j 0
      oneBad cfg j f Aj Fj w useCard
  | _ => false

theorem checkPairWitness_sound {n s : ℕ} {cfg : CapConfig n s} {st : State n}
    {dFun : Fin n → ℕ} {adj : Fin n → Fin n → Bool}
    (hR : Realized cfg dFun adj) (hV : StateValid cfg st dFun adj)
    {i j : Fin n} (hij : i ≠ j) {kind w : ℕ} {useCard : Bool}
    (hw : checkPairWitness cfg st i.val j.val (dFun i) (dFun j) (adj i j) kind w useCard = true) :
    False := by
  unfold checkPairWitness at hw
  rcases kind with _ | _ | _ | _
  · exact pairBad_sound hR hij (hV.adj_le_A i) (hV.adj_le_A j) (hV.F_le_adj i) (hV.F_le_adj j) hw
  · refine oneBad_sound hR i ?_ ?_ hw
    · intro z hz
      by_cases he : adj i j = true
      · rw [if_pos he]; exact hV.adj_le_A i z hz
      · rw [if_neg he, testBit_clearBit, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hV.adj_le_A i z hz, fun hzj => he (by rw [Fin.ext hzj.symm] at hz; exact hz)⟩
    · intro z hz
      by_cases he : adj i j = true
      · rw [if_pos he, testBit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hz
        rcases hz with h0 | h1
        · exact hV.F_le_adj i z h0
        · rw [Fin.ext h1.symm]; exact he
      · rw [if_neg he] at hz
        exact hV.F_le_adj i z hz
  · have hij_symm := hR.symm i j
    refine oneBad_sound hR j ?_ ?_ hw
    · intro z hz
      by_cases he : adj i j = true
      · rw [if_pos he]; exact hV.adj_le_A j z hz
      · rw [if_neg he, testBit_clearBit, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hV.adj_le_A j z hz, fun hzi => he (hij_symm.trans (by rw [Fin.ext hzi.symm] at hz; exact hz))⟩
    · intro z hz
      by_cases he : adj i j = true
      · rw [if_pos he, testBit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hz
        rcases hz with h0 | h1
        · exact hV.F_le_adj j z h0
        · rw [Fin.ext h1.symm]; exact hij_symm ▸ he
      · rw [if_neg he] at hz
        exact hV.F_le_adj j z hz
  · cases hw

/-- Check whether `(d, f, e)` is covered by one of the witnesses. -/
def hasWitness {n s : ℕ} (cfg : CapConfig n s) (st : State n) (i j d f : ℕ) (e : Bool)
    (witnesses : List (ℕ × ℕ × Bool × ℕ × ℕ × Bool)) : Bool :=
  witnesses.any fun (d', f', e', kind, w, useCard) =>
    decide (d' = d) && decide (f' = f) && decide (e' = e) &&
      checkPairWitness cfg st i j d f e kind w useCard

/-- Verify a certificate tree from state `st`, returning `Option (State n)`? No, directly `Bool`! -/
def checkCert {n s : ℕ} (cfg : CapConfig n s) (dMax : ℕ) (st : State n) : CertTree → Bool
  | .leaf => st.D.any (fun mask => decide (mask = 0))
  | .step (.killDeg i d w useCard) next =>
      if decide (i < n) && (st.D.getD i 0).testBit d && oneBad cfg i d (st.A.getD i 0) (st.F.getD i 0) w useCard then
        let st' := { st with D := st.D.set i (clearBit (st.D.getD i 0) d) }
        checkCert cfg dMax st' next
      else false
  | .step (.pairStep i j diMask djMask esMask witnesses) next =>
      if decide (i < j) && decide (j < n) then
        let oldDi := st.D.getD i 0
        let oldDj := st.D.getD j 0
        if ((diMask &&& oldDi) == diMask) && ((djMask &&& oldDj) == djMask) then
          let okElim := (List.range (dMax + 1)).all fun d =>
            !oldDi.testBit d ||
              (List.range (dMax + 1)).all fun f =>
                !oldDj.testBit f ||
                  [false, true].all fun e =>
                    !possible st i j e ||
                      (diMask.testBit d && djMask.testBit f && esMask.testBit (if e then 1 else 0)) ||
                        hasWitness cfg st i j d f e witnesses
          if okElim then
            let st1 := { st with D := (st.D.set i diMask).set j djMask }
            let st2 :=
              if esMask == 0 then { st1 with D := st1.D.set i 0 }
              else if esMask == 1 then fixEdge st1 i j false
              else if esMask == 2 then fixEdge st1 i j true
              else st1
            checkCert cfg dMax st2 next
          else false
        else false
      else false
  | .branch i j blue red =>
      if decide (i < j) && decide (j < n) then
        checkCert cfg dMax (fixEdge st i j false) blue &&
        checkCert cfg dMax (fixEdge st i j true) red
      else false

/-- **Master soundness theorem**: if `checkCert cfg dMax st cert = true` and
`∀ i, dFun i ≤ dMax`, then no realization `(dFun, adj)` can satisfy `StateValid cfg st dFun adj`. -/
theorem checkCert_sound {n s : ℕ} (cfg : CapConfig n s) (dMax : ℕ)
    (st : State n) (cert : CertTree)
    (hchk : checkCert cfg dMax st cert = true)
    (dFun : Fin n → ℕ) (adj : Fin n → Fin n → Bool)
    (hdMax : ∀ i : Fin n, dFun i ≤ dMax)
    (hR : Realized cfg dFun adj) (hV : StateValid cfg st dFun adj) : False := by
  induction cert generalizing st with
  | leaf =>
      unfold checkCert at hchk
      rw [List.any_eq_true] at hchk
      obtain ⟨m, hm, h0⟩ := hchk
      rw [decide_eq_true_eq] at h0
      subst h0
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hm
      have hidx_n : idx < n := by rw [← hV.lenD]; exact hidx
      have hdeg := hV.deg_mem ⟨idx, hidx_n⟩
      have hgetD : st.D.getD idx 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact hget
      rw [hgetD, Nat.zero_testBit] at hdeg
      cases hdeg
  | step ev next ih =>
      cases ev with
      | killDeg i d w useCard =>
          unfold checkCert at hchk
          split_ifs at hchk with hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨hin, hbit⟩, hbad⟩ := hc
          have hV' : StateValid cfg { st with D := st.D.set i (clearBit (st.D.getD i 0) d) } dFun adj := by
            refine ⟨hV.lenA, hV.lenF, by simp [hV.lenD], ?_, hV.adj_le_A, hV.F_le_adj⟩
            intro u
            by_cases hui : u.val = i
            · rw [hui, getD_set_eq _ (by rw [hV.lenD]; exact hin)]
              rw [testBit_clearBit, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨by rw [← hui]; exact hV.deg_mem u, fun heq => ?_⟩
              have hd_eq : dFun u = d := heq.symm
              rw [← hui, ← hd_eq] at hbad
              exact oneBad_sound hR u (hV.adj_le_A u) (hV.F_le_adj u) hbad
            · rw [getD_set_ne _ (Ne.symm hui)]
              exact hV.deg_mem u
          exact ih _ hchk hV'
      | pairStep i j diMask djMask esMask witnesses =>
          unfold checkCert at hchk
          by_cases hij_n : (decide (i < j) && decide (j < n)) = true
          · rw [if_pos hij_n] at hchk
            by_cases hsub : (((diMask &&& st.D.getD i 0) == diMask) &&
                ((djMask &&& st.D.getD j 0) == djMask)) = true
            · rw [if_pos hsub] at hchk
              dsimp only at hchk
              by_cases hok : ((List.range (dMax + 1)).all fun d =>
                  !(st.D.getD i 0).testBit d ||
                    (List.range (dMax + 1)).all fun f =>
                      !(st.D.getD j 0).testBit f ||
                        [false, true].all fun e =>
                          !possible st i j e ||
                              (diMask.testBit d && djMask.testBit f && esMask.testBit (if e then 1 else 0)) ||
                            hasWitness cfg st i j d f e witnesses) = true
              · rw [if_pos hok] at hchk
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hij_n
                obtain ⟨hij, hjn⟩ := hij_n
                have hin : i < n := lt_trans hij hjn
                let fi : Fin n := ⟨i, hin⟩
                let fj : Fin n := ⟨j, hjn⟩
                have hne : fi ≠ fj := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
                have hd_mem := hV.deg_mem fi
                have hf_mem := hV.deg_mem fj
                have he_poss := possible_of_valid hV fi fj
                by_cases hsurv : (diMask.testBit (dFun fi) && djMask.testBit (dFun fj) &&
                    esMask.testBit (if adj fi fj then 1 else 0)) = true
                · simp only [Bool.and_eq_true] at hsurv
                  obtain ⟨⟨hdi, hdj⟩, hes⟩ := hsurv
                  have hV1 : StateValid cfg { st with D := (st.D.set i diMask).set j djMask } dFun adj := by
                    refine ⟨hV.lenA, hV.lenF, by simp [hV.lenD], ?_, hV.adj_le_A, hV.F_le_adj⟩
                    intro u
                    by_cases huj : u.val = j
                    · rw [huj, getD_set_eq _ (by simp [hV.lenD]; exact hjn)]
                      have : u = fj := Fin.ext huj
                      rwa [this]
                    · rw [getD_set_ne _ (Ne.symm huj)]
                      by_cases hui : u.val = i
                      · rw [hui, getD_set_eq _ (by rw [hV.lenD]; exact hin)]
                        have : u = fi := Fin.ext hui
                        rwa [this]
                      · rw [getD_set_ne _ (Ne.symm hui)]
                        exact hV.deg_mem u
                  by_cases hes0 : (esMask == 0) = true
                  · rw [if_pos hes0] at hchk
                    have hes0' : esMask = 0 := beq_iff_eq.mp hes0
                    rw [hes0', Nat.zero_testBit] at hes
                    cases hes
                  · rw [if_neg hes0] at hchk
                    by_cases hes1 : (esMask == 1) = true
                    · rw [if_pos hes1] at hchk
                      have hes1' : esMask = 1 := beq_iff_eq.mp hes1
                      have hadj_false : adj fi fj = false := by
                        cases hc : adj fi fj
                        · rfl
                        · rw [hc, if_pos rfl, hes1'] at hes
                          cases hes
                      exact ih _ hchk (fixEdge_valid hR hV1 hne hadj_false)
                    · rw [if_neg hes1] at hchk
                      by_cases hes2 : (esMask == 2) = true
                      · rw [if_pos hes2] at hchk
                        have hes2' : esMask = 2 := beq_iff_eq.mp hes2
                        have hadj_true : adj fi fj = true := by
                          cases hc : adj fi fj
                          · rw [hc, hes2'] at hes
                            cases hes
                          · rfl
                        exact ih _ hchk (fixEdge_valid hR hV1 hne hadj_true)
                      · rw [if_neg hes2] at hchk
                        exact ih _ hchk hV1
                · rw [List.all_eq_true] at hok
                  have h1 := hok (dFun fi) (List.mem_range.mpr (Nat.lt_succ_of_le (hdMax fi)))
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
                  rcases h1 with hd0 | h1
                  · rw [hd_mem] at hd0; cases hd0
                  · rw [List.all_eq_true] at h1
                    have h2 := h1 (dFun fj) (List.mem_range.mpr (Nat.lt_succ_of_le (hdMax fj)))
                    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2
                    rcases h2 with hf0 | h2
                    · rw [hf_mem] at hf0; cases hf0
                    · rw [List.all_eq_true] at h2
                      have h3 := h2 (adj fi fj) (by cases adj fi fj <;> simp)
                      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h3
                      rcases h3 with (hp0 | hkept) | hwit
                      · rw [he_poss] at hp0; cases hp0
                      · exact hsurv hkept
                      · unfold hasWitness at hwit
                        rw [List.any_eq_true] at hwit
                        obtain ⟨⟨d', f', e', kind, w, useCard⟩, _, hmemw⟩ := hwit
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmemw
                        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hcw⟩ := hmemw
                        exact checkPairWitness_sound hR hV hne hcw
              · rw [if_neg hok] at hchk; cases hchk
            · rw [if_neg hsub] at hchk; cases hchk
          · rw [if_neg hij_n] at hchk; cases hchk
  | branch i j blue red ihb ihr =>
      unfold checkCert at hchk
      split_ifs at hchk with hij_n
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hij_n
      obtain ⟨hij, hjn⟩ := hij_n
      have hin : i < n := lt_trans hij hjn
      let fi : Fin n := ⟨i, hin⟩
      let fj : Fin n := ⟨j, hjn⟩
      have hne : fi ≠ fj := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
      rw [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hb, hr⟩
      cases hadj : adj fi fj
      · exact ihb _ hb (fixEdge_valid hR hV hne hadj)
      · exact ihr _ hr (fixEdge_valid hR hV hne hadj)

#print axioms oneBad_sound
#print axioms pairBad_sound
#print axioms checkCert_sound

end LeapsInBounds.Proofs.WeightedEdgeCover
