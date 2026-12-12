module

public import LeapsInBounds.Proofs.BookRamseyLowProfile112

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
/-! ## Cyclic `C₈` labeling, dihedral `D₈` symmetry, and pair-deficit matrix -/

def next8 (i : Fin 8) : Fin 8 := ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩
def prev8 (i : Fin 8) : Fin 8 := ⟨(i.val + 7) % 8, Nat.mod_lt _ (by omega)⟩

structure C8Labeling (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25))
    (ψ : Fin 8 ≃ {u // u ∈ S}) : Prop where
  adj : ∀ i j : Fin 8, A (ψ i).1 (ψ j).1 = 1 ↔ (j = next8 i ∨ j = prev8 i)

theorem c8Labeling_of_canon {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    {φ : Fin 25 → Fin 8} (hL : ProfileLabeling A S 8 [Comp.cycle 8] φ) :
    C8Labeling A S (equivOfLabeling8 hL) where
  adj i j := by
    rw [adj_equivOfLabeling8 hL]
    revert i j
    decide

def dih8 (s : Bool) (rot i : ℕ) : ℕ :=
  if s then (i + rot) % 8 else (8 - i % 8 + rot) % 8

def dih8Inv (s : Bool) (rot i : ℕ) : ℕ :=
  if s then (i + (8 - rot % 8)) % 8 else (8 - i % 8 + rot) % 8

theorem dih8_lt (s : Bool) (rot i : ℕ) : dih8 s rot i < 8 := by
  unfold dih8; split_ifs <;> exact Nat.mod_lt _ (by omega)

theorem dih8Inv_lt (s : Bool) (rot i : ℕ) : dih8Inv s rot i < 8 := by
  unfold dih8Inv; split_ifs <;> exact Nat.mod_lt _ (by omega)

theorem dih8_right_inv : ∀ (s : Bool) (rot i : Fin 8),
    dih8 s rot.val (dih8Inv s rot.val i.val) = i.val := by decide

theorem dih8_left_inv : ∀ (s : Bool) (rot i : Fin 8),
    dih8Inv s rot.val (dih8 s rot.val i.val) = i.val := by decide

theorem dih8_preserves_adj : ∀ (s : Bool) (rot i j : Fin 8),
    (⟨dih8 s rot.val j.val, dih8_lt s rot.val j.val⟩ =
        next8 ⟨dih8 s rot.val i.val, dih8_lt s rot.val i.val⟩ ∨
      ⟨dih8 s rot.val j.val, dih8_lt s rot.val j.val⟩ =
        prev8 ⟨dih8 s rot.val i.val, dih8_lt s rot.val i.val⟩) ↔
      (j = next8 i ∨ j = prev8 i) := by
  decide

def dihEquiv (s : Bool) (rot : Fin 8) : Fin 8 ≃ Fin 8 where
  toFun i := ⟨dih8 s rot.val i.val, dih8_lt s rot.val i.val⟩
  invFun i := ⟨dih8Inv s rot.val i.val, dih8Inv_lt s rot.val i.val⟩
  left_inv i := Fin.ext (dih8_left_inv s rot i)
  right_inv i := Fin.ext (dih8_right_inv s rot i)

theorem relabel_isC8 {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    {ψ : Fin 8 ≃ {u // u ∈ S}} (hC : C8Labeling A S ψ) (s : Bool) (rot : Fin 8) :
    C8Labeling A S ((dihEquiv s rot).trans ψ) where
  adj i j := by
    change A (ψ (dihEquiv s rot i)).1 (ψ (dihEquiv s rot j)).1 = 1 ↔ _
    rw [hC.adj]
    exact dih8_preserves_adj s rot i j

theorem relabelInv_isC8 {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    {ψ : Fin 8 ≃ {u // u ∈ S}} (hC : C8Labeling A S ψ) (s : Bool) (rot : Fin 8) :
    C8Labeling A S ((dihEquiv s rot).symm.trans ψ) where
  adj i j := by
    have h0 := (dih8_preserves_adj s rot ((dihEquiv s rot).symm i) ((dihEquiv s rot).symm j))
    have hi : dihEquiv s rot ((dihEquiv s rot).symm i) = i := (dihEquiv s rot).apply_symm_apply i
    have hj : dihEquiv s rot ((dihEquiv s rot).symm j) = j := (dihEquiv s rot).apply_symm_apply j
    change A (ψ ((dihEquiv s rot).symm i)).1 (ψ ((dihEquiv s rot).symm j)).1 = 1 ↔ _
    rw [hC.adj]
    have hi' : (⟨dih8 s rot.val ((dihEquiv s rot).symm i).val, dih8_lt s rot.val _⟩ : Fin 8) = i :=
      by simpa [dihEquiv] using hi
    have hj' : (⟨dih8 s rot.val ((dihEquiv s rot).symm j).val, dih8_lt s rot.val _⟩ : Fin 8) = j :=
      by simpa [dihEquiv] using hj
    rw [hi', hj'] at h0
    exact h0.symm

/-! ## Pairs `P₈`, capacities `CAP₈`, attachment masks `mask8`, and pair-deficit matrix `D` -/

def pairs8 : List (ℕ × ℕ) :=
  (List.range 8).flatMap fun i => ((List.range 8).filter (fun j => i < j)).map (i, ·)

def capAt8 (i j : ℕ) : ℕ :=
  let d := min (j - i) (8 - j + i)
  if d == 1 then 1 else if d == 2 then 2 else 3

def cap8 : List ℕ :=
  pairs8.map fun p => capAt8 p.1 p.2

def auts8 : List (Bool × Fin 8) :=
  [true, false].flatMap fun s => (List.finRange 8).map (s, ·)

theorem pairs8_len : pairs8.length = 28 := by decide
theorem cap8_len : cap8.length = 28 := by decide
theorem auts8_len : auts8.length = 16 := by decide

def permMask8 (s : Bool) (rot m : ℕ) : ℕ :=
  (List.range 8).foldl (fun acc i => acc + if m.testBit (dih8Inv s rot i) then 2 ^ i else 0) 0

def pairPerm8 (s : Bool) (rot : ℕ) : List ℕ :=
  pairs8.map fun (i, j) =>
    let a := dih8 s rot i
    let b := dih8 s rot j
    let p := if a < b then (a, b) else (b, a)
    pairs8.idxOf p

def permD8 (s : Bool) (rot : ℕ) (d : List ℕ) : List ℕ :=
  (pairPerm8 s rot).map fun k => d.getD k 0

theorem pairPerm8_lt :
    (auts8.all fun sr => (pairPerm8 sr.1 sr.2.val).all (· < 28)) = true := by decide

theorem pairPerm8_bij :
    (auts8.all fun sr =>
      (List.range 28).all fun k => (pairPerm8 sr.1 sr.2.val).any (· == k)) = true := by decide

def lexLeNatList : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexLeNatList as bs

def isLexMinD8 (d : List ℕ) : Bool :=
  auts8.all fun sr => lexLeNatList d (permD8 sr.1 sr.2.val d)

noncomputable def mask8 (A : Fin 25 → Fin 25 → ℤ) {S : Finset (Fin 25)}
    (ψ : Fin 8 ≃ {u // u ∈ S}) (t : Fin 25) : ℕ :=
  ∑ i : Fin 8, if A t (ψ i).1 = 1 then 2 ^ i.val else 0

theorem testBit_sum_pow2_8 (f : ℕ → Bool) (n k : ℕ) :
    (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0).testBit k =
      if k < n then f k else false := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      set s := ∑ i ∈ Finset.range n, if f i then 2 ^ i else 0
      have hs : s < 2 ^ n := by
        have hlt : ∀ m, (∑ i ∈ Finset.range m, if f i then 2 ^ i else 0) < 2 ^ m := by
          intro m; induction m with
          | zero => simp
          | succ m ihm => rw [Finset.sum_range_succ, pow_succ]; split_ifs <;> omega
        exact hlt n
      by_cases hkn : k < n
      · rw [if_pos (by omega : k < n + 1)]
        rcases Nat.pow_dvd_pow 2 hkn with ⟨q, hq⟩
        by_cases hfn : f n = true
        · rw [if_pos hfn, hq, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
          have hmul : s + 2 ^ (k + 1) * q = s + 2 ^ k * (2 * q) := by rw [pow_succ]; ring
          rw [hmul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left]
          simpa [hkn, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] using ih k
        · have hfn' : f n = false := Bool.eq_false_iff.mpr hfn
          simp only [hfn', Bool.false_eq_true, ↓reduceIte, add_zero]
          simpa [hkn] using ih k
      · by_cases heq : k = n
        · subst heq
          rw [if_pos (Nat.lt_succ_self k)]
          by_cases hfn : f k = true
          · rw [if_pos hfn, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
            have hdiv : (s + 2 ^ k) / 2 ^ k = 1 := by
              rw [Nat.add_div_right _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hs, zero_add]
            rw [hdiv]; simp [hfn]
          · have hfn' : f k = false := Bool.eq_false_iff.mpr hfn
            simp only [hfn', Bool.false_eq_true, ↓reduceIte, add_zero]
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hs]
        · rw [if_neg (by omega : ¬(k < n + 1))]
          have htot : s + (if f n = true then 2 ^ n else 0) < 2 ^ k := by
            have hp : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
            rw [pow_succ] at hp; split_ifs <;> omega
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt htot]

theorem testBit_mask8 (A : Fin 25 → Fin 25 → ℤ) {S : Finset (Fin 25)}
    (ψ : Fin 8 ≃ {u // u ∈ S}) (t : Fin 25) (i : Fin 8) :
    (mask8 A ψ t).testBit i.val = decide (A t (ψ i).1 = 1) := by
  unfold mask8
  rw [Finset.sum_congr rfl (fun j _ =>
    show (if A t (ψ j).1 = 1 then 2 ^ j.val else 0) =
        (if h : j.val < 8 then (if decide (A t (ψ ⟨j.val, h⟩).1 = 1) then 2 ^ j.val else 0) else 0) by
      simp [j.isLt])]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    if h : j < 8 then (if decide (A t (ψ ⟨j, h⟩).1 = 1) then 2 ^ j else 0) else 0) 8]
  let f : ℕ → Bool := fun j => if h : j < 8 then decide (A t (ψ ⟨j, h⟩).1 = 1) else false
  have hcongr : (∑ j ∈ Finset.range 8,
      if h : j < 8 then (if decide (A t (ψ ⟨j, h⟩).1 = 1) then 2 ^ j else 0) else 0) =
      ∑ j ∈ Finset.range 8, if f j then 2 ^ j else 0 :=
    Finset.sum_congr rfl (fun j hj => by have hj8 := Finset.mem_range.mp hj; simp [f, hj8])
  rw [hcongr, testBit_sum_pow2_8 f 8 i.val, if_pos i.isLt]
  simp [f, i.isLt]

theorem mask8_lt (A : Fin 25 → Fin 25 → ℤ) {S : Finset (Fin 25)}
    (ψ : Fin 8 ≃ {u // u ∈ S}) (t : Fin 25) : mask8 A ψ t < 256 := by
  unfold mask8
  have h1 : (∑ i : Fin 8, if A t (ψ i).1 = 1 then 2 ^ i.val else 0) ≤ ∑ i : Fin 8, 2 ^ i.val :=
    Finset.sum_le_sum (fun i _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _])
  have h2 : (∑ i : Fin 8, 2 ^ i.val) = 255 := by decide
  omega

theorem bitCount_mask8 (A : Fin 25 → Fin 25 → ℤ) {S : Finset (Fin 25)}
    (ψ : Fin 8 ≃ {u // u ∈ S}) (t : Fin 25) (ht3 : (∑ s ∈ S, A t s) = 3)
    (hbin : ∀ s ∈ S, A t s = 0 ∨ A t s = 1) :
    bitCount 8 (mask8 A ψ t) = 3 := by
  rw [bitCount_eq_sum]
  have hpt : (∑ i : Fin 8, if (mask8 A ψ t).testBit i.val = true then 1 else 0 : ℕ) =
      Int.toNat (∑ i : Fin 8, A t (ψ i).1) := by
    have hz : ((∑ i : Fin 8, if (mask8 A ψ t).testBit i.val = true then 1 else 0 : ℕ) : ℤ) =
        ∑ i : Fin 8, A t (ψ i).1 := by
      push_cast
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [testBit_mask8]
      rcases hbin (ψ i).1 (ψ i).2 with h0 | h0 <;> simp [h0]
    omega
  rw [hpt, sum_equiv_finset S ψ (fun s => A t s), ht3]
  decide
theorem mask8_relabelInv {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    (ψ : Fin 8 ≃ {u // u ∈ S}) (s : Bool) (rot : Fin 8) (t : Fin 25) :
    mask8 A ((dihEquiv s rot).symm.trans ψ) t = permMask8 s rot.val (mask8 A ψ t) := by
  let f := fun i => if (mask8 A ψ t).testBit (dih8Inv s rot.val i) then 2 ^ i else (0 : ℕ)
  have fold : ∀ n : ℕ, (List.range n).foldl (fun a i => a + f i) 0 = ∑ i ∈ Finset.range n, f i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih, Finset.sum_range_succ]
  change _ = (List.range 8).foldl (fun a i => a + f i) 0
  rw [fold, ← Fin.sum_univ_eq_sum_range]
  unfold mask8
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold f
  rw [testBit_mask8 A ψ t ⟨dih8Inv s rot.val i.val, dih8Inv_lt s rot.val i.val⟩]
  simp only [decide_eq_true_eq]
  rfl

/-! ## Pair multiplicities, capacities, row sums, and 4-subset filter -/

def pairMult8 (A : Fin 25 → Fin 25 → ℤ) {S : Finset (Fin 25)} (T : Finset (Fin 25))
    (ψ : Fin 8 ≃ {u // u ∈ S}) (i j : Fin 8) : ℕ :=
  (T.filter fun t => A t (ψ i).1 = 1 ∧ A t (ψ j).1 = 1).card

theorem pairMult8_symm (A : Fin 25 → Fin 25 → ℤ) {S : Finset (Fin 25)}
    (T : Finset (Fin 25)) (ψ : Fin 8 ≃ {u // u ∈ S}) (i j : Fin 8) :
    pairMult8 A T ψ i j = pairMult8 A T ψ j i := by
  unfold pairMult8; congr 1; ext t; simp [and_comm]

theorem pairMult8_le_cap {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hroot : RootPartition A r S T)
    (hu_deg : ∀ u, u ≠ r → deg A u = 9)
    {ψ : Fin 8 ≃ {u // u ∈ S}} (hC : C8Labeling A S ψ)
    {i j : Fin 8} (hij : i.val < j.val) :
    pairMult8 A T ψ i j ≤ capAt8 i.val j.val := by
  have hne : (ψ i).1 ≠ (ψ j).1 := fun he => by
    have := congrArg Fin.val (ψ.injective (Subtype.ext he)); omega
  have hpart := sum_partition S T r hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
    (fun z => A (ψ i).1 z * A z (ψ j).1)
  have hr1 : A (ψ i).1 r * A r (ψ j).1 = 1 := by
    rw [(h.symm (ψ i).1 r).trans (hroot.red_in_S _ (ψ i).2), hroot.red_in_S _ (ψ j).2, mul_one]
  have hT_eq : (∑ t ∈ T, A (ψ i).1 t * A t (ψ j).1) = (pairMult8 A T ψ i j : ℤ) := by
    unfold pairMult8
    have hpt : (∑ t ∈ T, A (ψ i).1 t * A t (ψ j).1) =
        ∑ t ∈ T, if A t (ψ i).1 = 1 ∧ A t (ψ j).1 = 1 then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [h.symm (ψ i).1 t]
      rcases h.binary t (ψ i).1 with hi0 | hi0 <;> rcases h.binary t (ψ j).1 with hj0 | hj0 <;>
        simp [hi0, hj0]
    rw [hpt, ← Finset.sum_filter]; simp
  have hS_eq : (∑ s ∈ S, A (ψ i).1 s * A s (ψ j).1) =
      ∑ k : Fin 8, if (k = next8 i ∨ k = prev8 i) ∧ (k = next8 j ∨ k = prev8 j) then 1 else 0 := by
    rw [← sum_equiv_finset S ψ (fun s => A (ψ i).1 s * A s (ψ j).1)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [h.symm (ψ k).1 (ψ j).1]
    by_cases hki : A (ψ i).1 (ψ k).1 = 1 <;> by_cases hkj : A (ψ j).1 (ψ k).1 = 1
    · have hk1 := (hC.adj i k).mp hki
      have hk2 := (hC.adj j k).mp hkj
      simp [hki, hkj, hk1, hk2]
    · have hk2 : ¬ (k = next8 j ∨ k = prev8 j) := fun hk => hkj ((hC.adj j k).mpr hk)
      rcases h.binary (ψ j).1 (ψ k).1 with h0 | h1
      · simp [h0, hk2]
      · exact absurd h1 hkj
    · have hk1 : ¬ (k = next8 i ∨ k = prev8 i) := fun hk => hki ((hC.adj i k).mpr hk)
      rcases h.binary (ψ i).1 (ψ k).1 with h0 | h1
      · simp [h0, hk1]
      · exact absurd h1 hki
    · have hk1 : ¬ (k = next8 i ∨ k = prev8 i) := fun hk => hki ((hC.adj i k).mpr hk)
      rcases h.binary (ψ i).1 (ψ k).1 with h0 | h1
      · simp [h0, hk1]
      · exact absurd h1 hki
  have hcase : ∀ a b : Fin 8, a.val < b.val →
      ((b = next8 a ∨ b = prev8 a) ∧
        (∑ k : Fin 8, if (k = next8 a ∨ k = prev8 a) ∧ (k = next8 b ∨ k = prev8 b) then (1 : ℤ) else 0) = 0 ∧
        capAt8 a.val b.val = 1) ∨
      (¬(b = next8 a ∨ b = prev8 a) ∧
        ((∑ k : Fin 8, if (k = next8 a ∨ k = prev8 a) ∧ (k = next8 b ∨ k = prev8 b) then (1 : ℤ) else 0) +
          capAt8 a.val b.val : ℤ) = 3) := by
    decide
  rcases hcase i j hij with ⟨hred, hS0, hcap1⟩ | ⟨hblue, hS_cap⟩
  · have hA1 : A (ψ i).1 (ψ j).1 = 1 := (hC.adj i j).mpr hred
    have hrc := h.red_cap (ψ i).1 (ψ j).1 hA1
    unfold common at hrc
    omega
  · have hA0 : A (ψ i).1 (ψ j).1 = 0 := by
      rcases h.binary (ψ i).1 (ψ j).1 with h0 | h1
      · exact h0
      · exact absurd ((hC.adj i j).mp h1) hblue
    have hdi9 := hu_deg (ψ i).1 (fun he => hroot.v_not_in_S (he ▸ (ψ i).2))
    have hdj9 := hu_deg (ψ j).1 (fun he => hroot.v_not_in_S (he ▸ (ψ j).2))
    have hbc := blue_pair_capacity h (ψ i).1 (ψ j).1 hne hA0
    unfold common at hbc
    omega

theorem pairMult8_row_sum {A : Fin 25 → Fin 25 → ℤ} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hTdeg : ∀ s ∈ S, ((extNbrs A T s).card : ℤ) = 6)
    (hSdeg : ∀ t ∈ T, (∑ s ∈ S, A t s) = 3)
    (ψ : Fin 8 ≃ {u // u ∈ S}) (i : Fin 8) :
    (∑ j ∈ Finset.univ.erase i, pairMult8 A T ψ i j) = 12 := by
  have hz : ((∑ j ∈ Finset.univ.erase i, pairMult8 A T ψ i j : ℕ) : ℤ) = 12 := by
    push_cast
    have hpt : ∀ j ∈ Finset.univ.erase i,
        (pairMult8 A T ψ i j : ℤ) = ∑ t ∈ T, if A t (ψ i).1 = 1 ∧ A t (ψ j).1 = 1 then (1 : ℤ) else 0 := by
      intro j _; unfold pairMult8; rw [← Finset.sum_filter]; simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    have ht_pt : ∀ t ∈ T,
        (∑ j ∈ Finset.univ.erase i, if A t (ψ i).1 = 1 ∧ A t (ψ j).1 = 1 then (1 : ℤ) else 0) =
          if A t (ψ i).1 = 1 then 2 else 0 := by
      intro t ht
      by_cases hti : A t (ψ i).1 = 1
      · rw [if_pos hti]
        have hsum3 := hSdeg t ht
        rw [← sum_equiv_finset S ψ (fun s => A t s), ← Finset.add_sum_erase Finset.univ (fun k => A t (ψ k).1) (Finset.mem_univ i), hti] at hsum3
        have hbin : ∀ j : Fin 8, A t (ψ j).1 = 0 ∨ A t (ψ j).1 = 1 := fun j => h.binary t (ψ j).1
        have hcongr : (∑ j ∈ Finset.univ.erase i, if A t (ψ i).1 = 1 ∧ A t (ψ j).1 = 1 then (1 : ℤ) else 0) =
            ∑ j ∈ Finset.univ.erase i, A t (ψ j).1 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rcases hbin j with h0 | h0 <;> simp [hti, h0]
        rw [hcongr]
        omega
      · rw [if_neg hti]
        exact Finset.sum_eq_zero (fun j _ => by simp [hti])
    rw [Finset.sum_congr rfl ht_pt]
    have hcnt : (∑ t ∈ T, if A t (ψ i).1 = 1 then (2 : ℤ) else 0) =
        2 * ((extNbrs A T (ψ i).1).card : ℤ) := by
      have hterm : ∀ t ∈ T, (if A t (ψ i).1 = 1 then (2 : ℤ) else 0) = 2 * if A (ψ i).1 t = 1 then 1 else 0 := by
        intro t _; rw [h.symm t (ψ i).1]; split_ifs <;> omega
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      unfold extNbrs
      rw [← Finset.sum_filter]; simp
    rw [hcnt, hTdeg (ψ i).1 (ψ i).2]
    norm_num
  omega

#print axioms mask8_relabelInv
#print axioms bitCount_mask8
#print axioms pairMult8_le_cap
#print axioms pairMult8_row_sum
end LeapsInBounds.Proofs.BookRamseyOneLow112
