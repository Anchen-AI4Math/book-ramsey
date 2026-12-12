module

public import LeapsInBounds.Proofs.BookRamseyDegreeTenCycles

@[expose] public section

/-!
# Dihedral Cycle-Mask Cover Checker for Degree-10 Long Cycles (`C₇..C₁₀`)

Formalizes PR #11's exact cycle-pattern elimination and forced exterior mask-multiset
certification for long induced cycle components `C_L` (`L ∈ {7, 8, 9, 10}`):

* `three_bit_deficit_eq`: equality cases when a cycle vertex has degree 9.
* `CycleComponent.dihedral`: dihedral symmetry action on `CycleComponent A S L`.
* `CycleCert` / `checkCycleCert_sound`: finite Farkas + binary branching + dihedral
  target verification over `allowedMasks L d`.
* `exclude_of_cycleCert` / `forced_target_of_cycleCert`: direct graph-level theorems
  from `CycleComponent A S L` to either `False` (`L = 10`) or forced dihedral alignment
  with `targetMasks L` (`L ∈ {7, 8, 9}`).
-/

namespace LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyPaperCounts
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyMinSeven
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycles

/-! ## Local arithmetic helpers (aligned with `BookRamseyDegreeTenCycles`) -/

private theorem sum_filter_one_eq_card' {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, f x = 0 ∨ f x = 1) :
    (∑ x ∈ s, f x) = ((s.filter (fun x => f x = 1)).card : ℤ) := by
  have hterm : ∀ x ∈ s, f x = if f x = 1 then (1 : ℤ) else 0 := by
    intro x hx
    rcases hf x hx with h0 | h1 <;> simp [*]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  simp

private theorem card_T_eq_14 {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (hroot : RootedSetup A r S T) (hS : S.card = 10) : (T.card : ℤ) = 14 := by
  have h1 := card_T hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
  have h2 : (S.card : ℤ) = 10 := by exact_mod_cast hS
  omega

/-- When a cycle vertex `cyc i` has red degree 9, the three-bit deficit sum identity
forces `n000 = n111 = 0`, adjacent exterior common neighbors `= 1`, and distance-2
exterior common neighbors `= deg(u₁) + deg(u₃) - 16`. -/
theorem three_bit_deficit_eq {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T) (hS : S.card = 10)
    {L : ℕ} (C : CycleComponent A S L) (i : Fin L)
    (hd9 : deg A (C.cyc i) = 9) :
    let u₁ := C.cyc (prevL C.hL i)
    let u₂ := C.cyc i
    let u₃ := C.cyc (nextL C.hL i)
    ((T.filter (fun t => A u₁ t = 0 ∧ A u₂ t = 0 ∧ A u₃ t = 0)).card : ℤ) = 0 ∧
    ((T.filter (fun t => A u₁ t = 1 ∧ A u₂ t = 1 ∧ A u₃ t = 1)).card : ℤ) = 0 ∧
    (extCommon A T u₁ u₂ : ℤ) = 1 ∧
    (extCommon A T u₂ u₃ : ℤ) = 1 ∧
    (extCommon A T u₁ u₃ : ℤ) = deg A u₁ + deg A u₃ - 16 := by
  intro u₁ u₂ u₃
  have hTcard := card_T_eq_14 hroot hS
  have h3 := three_bit_deficit_ineq h hroot hS C i
  dsimp only at h3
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
      sum_filter_one_eq_card' T (A u₁) (fun t _ => h.binary u₁ t)
    have hs2 : (∑ t ∈ T, A u₂ t) = ((extNbrs A T u₂).card : ℤ) :=
      sum_filter_one_eq_card' T (A u₂) (fun t _ => h.binary u₂ t)
    have hs3 : (∑ t ∈ T, A u₃ t) = ((extNbrs A T u₃).card : ℤ) :=
      sum_filter_one_eq_card' T (A u₃) (fun t _ => h.binary u₃ t)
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
  dsimp only [u₁, u₂, u₃] at hsum_id h000 h111 hn1 hn2 hn3 hd9 ⊢
  have hnn1 : (0 : ℤ) ≤ ((T.filter (fun t =>
      A (C.cyc (prevL C.hL i)) t = 0 ∧ A (C.cyc i) t = 0 ∧
      A (C.cyc (nextL C.hL i)) t = 0)).card : ℤ) := Int.natCast_nonneg _
  have hnn2 : (0 : ℤ) ≤ ((T.filter (fun t =>
      A (C.cyc (prevL C.hL i)) t = 1 ∧ A (C.cyc i) t = 1 ∧
      A (C.cyc (nextL C.hL i)) t = 1)).card : ℤ) := Int.natCast_nonneg _
  omega

/-! ## Dihedral action on `Fin L` and `CycleComponent` -/

private theorem mod_add_eq {a b L : ℕ} (ha : a < L) (hb : b < L) :
    (a + b) % L = if a + b < L then a + b else a + b - L := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem mod_add_shift {a shift L : ℕ} (ha : a < L) :
    (a + shift) % L = if a + shift % L < L then a + shift % L else a + shift % L - L := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le a) ha
  have hs : shift % L < L := Nat.mod_lt _ hL
  rw [Nat.add_mod, Nat.mod_eq_of_lt ha, mod_add_eq ha hs]

def dihedralIdx {L : ℕ} (hL : 0 < L) (rev : Bool) (shift : ℕ) (i : Fin L) : Fin L :=
  ⟨(if rev then (L - i.val % L) + shift else i.val + shift) % L, Nat.mod_lt _ hL⟩

private theorem flip_mod {a L : ℕ} (ha : a < L) : (L - a) % L = if a = 0 then 0 else L - a := by
  by_cases h0 : a = 0 <;> simp [h0]
  exact Nat.mod_eq_of_lt (by omega)

theorem dihedralIdx_inj {L : ℕ} (hL : 0 < L) (rev : Bool) (shift : ℕ) :
    Function.Injective (dihedralIdx hL rev shift) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  dsimp [dihedralIdx] at hv
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have hs : shift % L < L := Nat.mod_lt _ hL
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv
    rw [mod_add_shift hi, mod_add_shift hj] at hv
    split_ifs at hv <;> omega
  · simp only [↓reduceIte, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    rw [Nat.add_mod (L - i.val) shift L, Nat.add_mod (L - j.val) shift L,
      flip_mod hi, flip_mod hj] at hv
    have hfi : (if i.val = 0 then 0 else L - i.val) < L := by split_ifs <;> omega
    have hfj : (if j.val = 0 then 0 else L - j.val) < L := by split_ifs <;> omega
    rw [mod_add_eq hfi hs, mod_add_eq hfj hs] at hv
    split_ifs at hv <;> omega

private theorem dihedralIdx_nextL {L : ℕ} (hL : 7 ≤ L) (rev : Bool) (shift : ℕ) (i : Fin L) :
    dihedralIdx (by omega) rev shift (nextL hL i) =
      if rev then prevL hL (dihedralIdx (by omega) rev shift i)
      else nextL hL (dihedralIdx (by omega) rev shift i) := by
  apply Fin.ext
  have hi := i.isLt
  have hL0 : 0 < L := by omega
  have hs : shift % L < L := Nat.mod_lt _ hL0
  cases rev
  · by_cases h1 : i.val + 1 < L
    · have hmod_i := mod_add_shift (shift := shift) hi
      have hmod_i1 := mod_add_shift (shift := shift) h1
      simp only [dihedralIdx, nextL, Bool.false_eq_true, ↓reduceIte, h1, hmod_i, hmod_i1]
      split_ifs <;> omega
    · have hi_eq : i.val = L - 1 := by omega
      have hn1 : ¬(L - 1 + 1 < L) := by omega
      have hmod_L1 := mod_add_shift (a := L - 1) (shift := shift) (L := L) (by omega)
      simp only [dihedralIdx, nextL, Bool.false_eq_true, ↓reduceIte, hi_eq, hn1, Nat.zero_add,
        hmod_L1]
      by_cases hz : shift % L = 0
      · simp [hz, hL0]; omega
      · have hge : ¬(L - 1 + shift % L < L) := by omega
        have hlt : L - 1 + shift % L - L + 1 < L := by omega
        simp [hge, hlt]; omega
  · by_cases h0 : i.val = 0
    · have hL1 : 0 + 1 < L := by omega
      have hm1 : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
      have hsub1 : L - 1 < L := by omega
      simp only [dihedralIdx, nextL, prevL, ↓reduceIte, h0, hL1, Nat.mod_eq_of_lt hL0,
        Nat.sub_zero, Nat.zero_add, hm1, Nat.add_mod L shift L, Nat.mod_self, zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt hs, mod_add_shift hsub1]
      split_ifs <;> omega
    · have h1_pos : L - i.val < L := by omega
      by_cases h1 : i.val + 1 < L
      · have hsub1 : L - (i.val + 1) < L := by omega
        simp only [dihedralIdx, nextL, prevL, ↓reduceIte, Nat.mod_eq_of_lt hi,
          Nat.mod_eq_of_lt h1, h1, mod_add_shift h1_pos, mod_add_shift hsub1]
        split_ifs <;> omega
      · have hi_eq : i.val = L - 1 := by omega
        simp only [dihedralIdx, nextL, prevL, ↓reduceIte, Nat.mod_eq_of_lt hi, h1, Nat.zero_mod,
          Nat.sub_zero, Nat.add_mod L shift L, Nat.mod_self, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt hs, mod_add_shift h1_pos]
        split_ifs <;> omega

private theorem dihedralIdx_prevL {L : ℕ} (hL : 7 ≤ L) (rev : Bool) (shift : ℕ) (i : Fin L) :
    dihedralIdx (by omega) rev shift (prevL hL i) =
      if rev then nextL hL (dihedralIdx (by omega) rev shift i)
      else prevL hL (dihedralIdx (by omega) rev shift i) := by
  have h0 := dihedralIdx_nextL hL rev shift (prevL hL i)
  rw [nextL_prevL hL i] at h0
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    rw [h0, prevL_nextL hL]
  · simp only [↓reduceIte] at h0 ⊢
    rw [h0, nextL_prevL hL]

def dihedralCycle {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {L : ℕ}
    (C : CycleComponent A S L) (rev : Bool) (shift : ℕ) : CycleComponent A S L where
  hL := C.hL
  cyc i := C.cyc (dihedralIdx (by have := C.hL; omega) rev shift i)
  memS i := C.memS _
  inj _ _ he := dihedralIdx_inj (by have := C.hL; omega) rev shift (C.inj he)
  adjS i u hu := by
    rw [C.adjS (dihedralIdx (by have := C.hL; omega) rev shift i) u hu,
      dihedralIdx_prevL C.hL rev shift i, dihedralIdx_nextL C.hL rev shift i]
    cases rev <;> simp [or_comm]

/-! ## Canonical dihedral pattern & `CycleSystem` -/

def applyDihedralDeg (L : ℕ) (rev : Bool) (shift : ℕ) (d : List ℕ) : List ℕ :=
  (List.range L).map fun i =>
    d.getD ((if rev then (L - i % L) + shift else i + shift) % L) 0

def lexLtList : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x != y then decide (x < y) else lexLtList xs ys

def minCanonStep (L : ℕ) (best : List ℕ × Bool × ℕ) (rev : Bool) (shift : ℕ)
    (d : List ℕ) : List ℕ × Bool × ℕ :=
  let cand := applyDihedralDeg L rev shift d
  if lexLtList cand best.1 then (cand, rev, shift) else best

def findMinCanon (L : ℕ) (d : List ℕ) : List ℕ × Bool × ℕ :=
  let opts := [(false, 0)] ++
    ((List.range L).map (false, ·)) ++ ((List.range L).map (true, ·))
  opts.foldl (fun acc (sr : Bool × ℕ) => minCanonStep L acc sr.1 sr.2 d)
    (applyDihedralDeg L false 0 d, false, 0)

def canonDeg (L : ℕ) (d : List ℕ) : List ℕ := (findMinCanon L d).1

def prefixOKAux (L x : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | d, y :: ys =>
    (if d ≤ 1 || d == L - 1 then true
     else if d == 2 || d == L - 2 then decide (16 ≤ x + y)
     else decide (15 ≤ x + y)) &&
    prefixOKAux L x (d + 1) ys

def goValid (L : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 =>
    (goValid L k).flatMap fun xs =>
      ([7, 8, 9].filter (fun x => prefixOKAux L x 1 xs)).map (· :: xs)

def pairCapOK (L : ℕ) (d : List ℕ) : Bool :=
  (List.range L).all fun i =>
    ((List.range L).drop (i + 1)).all fun j =>
      let dist := min (j - i) (L - j + i)
      if dist ≤ 1 then true
      else if dist == 2 then decide (16 ≤ d.getD i 0 + d.getD j 0)
      else decide (15 ≤ d.getD i 0 + d.getD j 0)

def allValidCanonDegs (L : ℕ) : List (List ℕ) :=
  ((goValid L L).map (canonDeg L)).eraseDups

def applyDihedralMask (L : ℕ) (rev : Bool) (shift : ℕ) (m : ℕ) : ℕ :=
  (List.range L).foldl (fun acc i =>
    let idx := (if rev then (L - i % L) + shift else i + shift) % L
    if m.testBit idx then acc ||| (1 <<< i) else acc) 0

def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

theorem insertNat_perm (x : ℕ) (l : List ℕ) : (insertNat x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertNat]
  | cons y ys ih =>
    unfold insertNat
    split_ifs
    · exact List.Perm.refl _
    · exact List.Perm.trans (List.Perm.cons y ih) (List.Perm.swap x y ys)

theorem sortNat_perm (l : List ℕ) : (sortNat l).Perm l := by
  induction l with
  | nil => simp [sortNat]
  | cons x xs ih =>
    unfold sortNat
    exact List.Perm.trans (insertNat_perm x (sortNat xs)) (List.Perm.cons x ih)

def targetMasks (L : ℕ) : List ℕ :=
  match L with
  | 7 => [19, 21, 25, 37, 38, 41, 42, 50, 73, 74, 76, 82, 84, 100]
  | 8 => [37, 41, 51, 73, 74, 82, 85, 102, 146, 148, 153, 164, 170, 204]
  | 9 => [73, 83, 101, 146, 153, 165, 166, 202, 297, 298, 306, 332, 340, 404]
  | _ => []

def pow2 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | n => 2 ^ n

theorem pow2_eq (i : ℕ) : pow2 i = 2 ^ i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> rfl

def fastBit (m i : ℕ) : Bool := (m / pow2 i) % 2 == 1

theorem fastBit_eq_testBit (m i : ℕ) : fastBit m i = m.testBit i := by
  unfold fastBit
  rw [pow2_eq, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ i) with h | h <;> simp [h]

def badBit (L m i : ℕ) : Bool :=
  let b0 := fastBit m ((i + L - 1) % L)
  let b1 := fastBit m i
  let b2 := fastBit m ((i + 1) % L)
  (b0 == b1) && (b1 == b2)

def allowedMasks (L : ℕ) (d : List ℕ) : List ℕ :=
  (List.range (2 ^ L)).filter fun m =>
    (List.range L).all fun i => !(d.getD i 0 == 9 && badBit L m i)

inductive RowKind : Type where
  | all : RowKind
  | bit (i : ℕ) : RowKind
  | pair (i j : ℕ) : RowKind
  | bad (i : ℕ) : RowKind
  deriving DecidableEq, Repr, Inhabited

def RowKind.hit (L m : ℕ) : RowKind → Bool
  | .all => true
  | .bit i => fastBit m i
  | .pair i j => fastBit m i && fastBit m j
  | .bad i => badBit L m i

structure CycleRow where
  rhs : ℤ
  eq : Bool
  kind : RowKind
  deriving DecidableEq, Repr, Inhabited

private theorem testBit_foldl_or {n : ℕ} (p : ℕ → Bool) :
    ∀ l : List ℕ, ∀ init idx : ℕ,
      (l.foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) init).testBit idx =
        (init.testBit idx || (decide (idx ∈ l) && p idx)) := by
  intro l
  induction l with
  | nil => intro init idx; simp
  | cons a l ih =>
    intro init idx
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases ha : p a = true
    · simp only [ha, ↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hidx : idx = a
      · subst hidx; simp [ha]
      · have : decide (a = idx) = false := decide_eq_false (Ne.symm hidx)
        simp [this, hidx]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      by_cases hidx : idx = a
      · subst hidx; simp [ha]
      · simp [hidx]

def buildPairRows (L : ℕ) (d : List ℕ) : List CycleRow :=
  (List.range L).flatMap fun i =>
    ((List.range L).drop (i + 1)).map fun j =>
      let dist := min (j - i) (L - j + i)
      if dist == 1 then
        { rhs := 1
          eq := (d.getD i 0 == 9) || (d.getD j 0 == 9)
          kind := .pair i j }
      else
        let isD2 := (dist == 2)
        let mid := if j - i == 2 then i + 1 else (j + 1) % L
        let cap : ℤ := (d.getD i 0 : ℤ) + (d.getD j 0 : ℤ) - 15 - (if isD2 then 1 else 0)
        { rhs := cap
          eq := isD2 && (d.getD mid 0 == 9)
          kind := .pair i j }

def buildCycleRows (L : ℕ) (d : List ℕ) : List CycleRow :=
  let row0 : CycleRow := { rhs := 14, eq := true, kind := .all }
  let degRows : List CycleRow := (List.range L).map fun i =>
    { rhs := (d.getD i 0 : ℤ) - 3
      eq := true
      kind := .bit i }
  let pairRows := buildPairRows L d
  let badRows : List CycleRow := ((List.range L).filter (fun i => d.getD i 0 != 9)).map fun i =>
    { rhs := 9 - (d.getD i 0 : ℤ)
      eq := false
      kind := .bad i }
  [row0] ++ degRows ++ pairRows ++ badRows

/-! ## `CycleCert` verifier & soundness -/

inductive CycleCert : Type where
  | negRow (r : ℕ) : CycleCert
  | emptyEq (r : ℕ) : CycleCert
  | farkas (y : List ℤ) : CycleCert
  | branch (idx : ℕ) (left right : CycleCert) : CycleCert
  | doneTarget (rev : Bool) (shift : ℕ) : CycleCert
  deriving DecidableEq, Repr

def dropZeroRows (L : ℕ) (rows : List CycleRow) (allowed : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let zeroRows := rows.filter (fun row => row.rhs == 0)
  match zeroRows with
  | [] => allowed
  | _ => allowed.filter fun p => zeroRows.all fun row => !row.kind.hit L p.2

def listSumCol (L m : ℕ) : List CycleRow → List ℤ → ℤ
  | row :: rs, y :: ys =>
    (if y == 0 then 0 else if row.kind.hit L m then y else 0) + listSumCol L m rs ys
  | _, _ => 0

def activePairs : List CycleRow → List ℤ → List (CycleRow × ℤ)
  | r :: rs, v :: vs => if v == 0 then activePairs rs vs else (r, v) :: activePairs rs vs
  | _, _ => []

def pairsSumCol (L m : ℕ) : List (CycleRow × ℤ) → ℤ
  | (r, v) :: rest => (if r.kind.hit L m then v else 0) + pairsSumCol L m rest
  | [] => 0

private theorem pairsSumCol_activePairs (L m : ℕ) (rows : List CycleRow) (ys : List ℤ) :
    pairsSumCol L m (activePairs rows ys) = listSumCol L m rows ys := by
  induction rows generalizing ys with
  | nil => cases ys <;> rfl
  | cons r rs ih =>
    cases ys with
    | nil => rfl
    | cons v vs =>
      unfold activePairs listSumCol
      by_cases hv : v = 0
      · subst hv; simp [ih vs]
      · have hbeq : (v == 0) = false := beq_false_of_ne hv
        simp [hbeq, pairsSumCol, ih vs]

def listSumRHS : List CycleRow → List ℤ → ℤ
  | row :: rs, y :: ys => y * row.rhs + listSumRHS rs ys
  | _, _ => 0

def farkasNonnegCheck : List CycleRow → List ℤ → Bool
  | row :: rs, y :: ys => (row.eq || decide (0 ≤ y)) && farkasNonnegCheck rs ys
  | [], [] => true
  | _, _ => false

def checkCycleCertAux (L : ℕ) (d masks : List ℕ) (checkLeaf : Bool) :
    Bool → CycleCert → List CycleRow → List (ℕ × ℕ) → List ℕ → Bool
  | needDrop, cert, rows, allowed, picked =>
    match cert with
    | .negRow r =>
      match rows[r]? with
      | some row => decide (row.rhs < 0)
      | none => false
    | .emptyEq r =>
      let alw := if needDrop then dropZeroRows L rows allowed else allowed
      match rows[r]? with
      | some row => row.eq && decide (0 < row.rhs) && alw.all (fun p => !row.kind.hit L p.2)
      | none => false
    | .farkas y =>
      let alw := if needDrop then dropZeroRows L rows allowed else allowed
      let pairs := activePairs rows y
      farkasNonnegCheck rows y &&
      decide (listSumRHS rows y < 0) &&
      alw.all (fun p => decide (0 ≤ pairsSumCol L p.2 pairs))
    | .branch idx left right =>
      let alw := if needDrop then dropZeroRows L rows allowed else allowed
      let m := masks.getD idx 0
      let rowsRight := rows.map fun row =>
        if row.kind.hit L m then { row with rhs := row.rhs - 1 } else row
      checkCycleCertAux L d masks checkLeaf false left rows (alw.filter (fun p => p.1 != idx)) picked &&
      checkCycleCertAux L d masks checkLeaf true right rowsRight alw (idx :: picked)
    | .doneTarget rev shift =>
      checkLeaf &&
      (d == List.replicate L 9) &&
      match rows with
      | row0 :: rest =>
        row0.eq && decide (row0.rhs == 0) &&
        rest.all (fun r => (!r.eq || decide (r.rhs == 0)) && decide (0 ≤ r.rhs)) &&
        ((sortNat (picked.map (fun idx => applyDihedralMask L rev shift (masks.getD idx 0)))) ==
          targetMasks L)
      | [] => false

def checkCycleCert (L : ℕ) (d : List ℕ) (checkLeaf : Bool) (cert : CycleCert) : Bool :=
  let masks := allowedMasks L d
  let rows := buildCycleRows L d
  checkCycleCertAux L d masks checkLeaf true cert rows ((List.range masks.length).zip masks) []

def rowSum (L : ℕ) (masks : List ℕ) (kind : RowKind) (cnt : ℕ → ℕ) : ℤ :=
  ∑ idx ∈ Finset.range masks.length, if kind.hit L (masks.getD idx 0) then (cnt idx : ℤ) else 0

theorem rowSum_nonneg (L : ℕ) (masks : List ℕ) (kind : RowKind) (cnt : ℕ → ℕ) :
    0 ≤ rowSum L masks kind cnt := by
  unfold rowSum
  exact Finset.sum_nonneg (fun idx _ => by split_ifs <;> exact Int.natCast_nonneg _)

theorem single_le_rowSum {L : ℕ} {masks : List ℕ} {kind : RowKind} {cnt : ℕ → ℕ} {idx : ℕ}
    (hidx : idx ∈ Finset.range masks.length) (hhit : kind.hit L (masks.getD idx 0) = true) :
    (cnt idx : ℤ) ≤ rowSum L masks kind cnt := by
  unfold rowSum
  have hs := Finset.single_le_sum (s := Finset.range masks.length)
    (f := fun j => if kind.hit L (masks.getD j 0) then (cnt j : ℤ) else 0)
    (fun j _ => by split_ifs <;> exact Int.natCast_nonneg _) hidx
  rw [if_pos hhit] at hs
  exact hs

def RowsRealized (L : ℕ) (masks : List ℕ) (rows : List CycleRow)
    (allowed : List (ℕ × ℕ)) (cnt : ℕ → ℕ) : Prop :=
  (∀ p ∈ allowed, p.1 < masks.length ∧ p.2 = masks.getD p.1 0) ∧
  (∀ idx ∈ Finset.range masks.length, (∀ m, (idx, m) ∉ allowed) → cnt idx = 0) ∧
  (∀ row ∈ rows,
    (row.eq = true → rowSum L masks row.kind cnt = row.rhs) ∧
    (row.eq = false → rowSum L masks row.kind cnt ≤ row.rhs))

theorem dropZeroRows_realized {L : ℕ} {masks : List ℕ} {rows : List CycleRow}
    {allowed : List (ℕ × ℕ)} {cnt : ℕ → ℕ}
    (hR : RowsRealized L masks rows allowed cnt) :
    RowsRealized L masks rows (dropZeroRows L rows allowed) cnt := by
  refine ⟨?_, ?_, hR.2.2⟩
  · intro p hp
    unfold dropZeroRows at hp
    dsimp only at hp
    cases hz : rows.filter (fun row => row.rhs == 0) with
    | nil => simp [hz] at hp; exact hR.1 p hp
    | cons rz rzs =>
      simp only [hz] at hp
      rw [List.mem_filter] at hp
      exact hR.1 p hp.1
  · intro idx hidx hnot
    by_cases ha : (idx, masks.getD idx 0) ∈ allowed
    · have hnot' : (idx, masks.getD idx 0) ∉ dropZeroRows L rows allowed := hnot _
      unfold dropZeroRows at hnot'
      dsimp only at hnot'
      cases hz : rows.filter (fun row => row.rhs == 0) with
      | nil => simp [hz] at hnot'; exact absurd ha hnot'
      | cons rz rzs =>
        simp only [hz, List.mem_filter, not_and] at hnot'
        have hall := hnot' ha
        simp only [List.all_eq_true, Bool.not_eq_true', Bool.not_eq_false, not_forall] at hall
        rcases hall with ⟨row, hmemz, hhit⟩
        have hmem_filt : row ∈ rows.filter (fun row => row.rhs == 0) := by rw [hz]; exact hmemz
        rw [List.mem_filter, beq_iff_eq] at hmem_filt
        rcases hmem_filt with ⟨hmem, hr0⟩
        have hle : rowSum L masks row.kind cnt ≤ 0 := by
          have hr := hR.2.2 row hmem
          cases heq : row.eq
          · rw [← hr0]; exact hr.2 heq
          · rw [hr.1 heq, hr0]
        have hge := single_le_rowSum (cnt := cnt) hidx hhit
        omega
    · refine hR.2.1 idx hidx (fun m hm => ?_)
      have hm_eq := (hR.1 (idx, m) hm).2
      dsimp only at hm_eq
      subst hm_eq
      exact ha hm

def listSumRowCounts (L : ℕ) (masks : List ℕ) (rows : List CycleRow) (ys : List ℤ)
    (cnt : ℕ → ℕ) : ℤ :=
  match rows, ys with
  | row :: rs, y :: ys => y * rowSum L masks row.kind cnt + listSumRowCounts L masks rs ys cnt
  | _, _ => 0

private theorem listSumRowCounts_le_rhs {L : ℕ} {masks : List ℕ} (rows : List CycleRow)
    (ys : List ℤ) (cnt : ℕ → ℕ) (hf : farkasNonnegCheck rows ys = true)
    (hrows : ∀ row ∈ rows,
      (row.eq = true → rowSum L masks row.kind cnt = row.rhs) ∧
      (row.eq = false → rowSum L masks row.kind cnt ≤ row.rhs)) :
    listSumRowCounts L masks rows ys cnt ≤ listSumRHS rows ys := by
  induction rows generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [listSumRowCounts, listSumRHS]
    | cons _ _ => simp [farkasNonnegCheck] at hf
  | cons row rs ih =>
    cases ys with
    | nil => simp [farkasNonnegCheck] at hf
    | cons y ys =>
      simp only [farkasNonnegCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
      simp only [listSumRowCounts, listSumRHS]
      have hsub := ih ys hf.2 (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
      have hr := hrows row (List.mem_cons_self ..)
      have hhead : y * rowSum L masks row.kind cnt ≤ y * row.rhs := by
        rcases hf.1 with heq | hy
        · rw [hr.1 heq]
        · cases he : row.eq
          · exact mul_le_mul_of_nonneg_left (hr.2 he) hy
          · rw [hr.1 he]
      linarith

private theorem listSumRowCounts_eq_col {L : ℕ} {masks : List ℕ} (rows : List CycleRow)
    (ys : List ℤ) (cnt : ℕ → ℕ) :
    listSumRowCounts L masks rows ys cnt =
      ∑ idx ∈ Finset.range masks.length, (cnt idx : ℤ) * listSumCol L (masks.getD idx 0) rows ys := by
  induction rows generalizing ys with
  | nil =>
    cases ys <;> simp [listSumRowCounts, listSumCol]
  | cons row rs ih =>
    cases ys with
    | nil => simp [listSumRowCounts, listSumCol]
    | cons y ys =>
      simp only [listSumRowCounts, listSumCol, ih ys]
      have hleft : y * rowSum L masks row.kind cnt =
          ∑ idx ∈ Finset.range masks.length,
            (cnt idx : ℤ) * (if y == 0 then 0 else if row.kind.hit L (masks.getD idx 0) then y else 0) := by
        unfold rowSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun idx _ => ?_)
        by_cases hy : y = 0
        · subst hy; simp
        · have hbeq : (y == 0) = false := beq_false_of_ne hy
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> ring
      rw [hleft, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun idx _ => by ring)

private theorem rowSum_sub_one {L : ℕ} {masks : List ℕ} {idx0 : ℕ}
    (hidx0 : idx0 ∈ Finset.range masks.length) (kind : RowKind) (cnt : ℕ → ℕ) (hpos : 1 ≤ cnt idx0) :
    let cnt' := fun j => if j = idx0 then cnt j - 1 else cnt j
    rowSum L masks kind cnt' =
      if kind.hit L (masks.getD idx0 0) then rowSum L masks kind cnt - 1 else rowSum L masks kind cnt := by
  intro cnt'
  unfold rowSum
  have hsub : ∀ j ∈ Finset.range masks.length,
      (if kind.hit L (masks.getD j 0) then (cnt' j : ℤ) else 0) =
        (if kind.hit L (masks.getD j 0) then (cnt j : ℤ) else 0) -
          (if j = idx0 ∧ kind.hit L (masks.getD idx0 0) = true then 1 else 0) := by
    intro j _
    by_cases hj : j = idx0
    · subst hj
      by_cases hb : kind.hit L (masks.getD j 0) = true
      · dsimp only [cnt']
        have hand : j = j ∧ kind.hit L (masks.getD j 0) = true := ⟨rfl, hb⟩
        rw [if_pos hb, if_pos hb, if_pos hand, if_pos rfl]; omega
      · dsimp only [cnt']
        have hnot : ¬(j = j ∧ kind.hit L (masks.getD j 0) = true) := fun h => hb h.2
        rw [if_neg hb, if_neg hb, if_neg hnot]; ring
    · dsimp only [cnt']
      have hnot : ¬(j = idx0 ∧ kind.hit L (masks.getD idx0 0) = true) := fun h => hj h.1
      rw [if_neg hj, if_neg hnot]; ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib]
  have hdelta : (∑ j ∈ Finset.range masks.length,
        (if j = idx0 ∧ kind.hit L (masks.getD idx0 0) = true then (1 : ℤ) else 0)) =
      if kind.hit L (masks.getD idx0 0) = true then 1 else 0 := by
    by_cases hb : kind.hit L (masks.getD idx0 0) = true
    · simp only [hb, and_true, ↓reduceIte]
      have : (Finset.range masks.length).filter (fun j => j = idx0) = {idx0} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.mem_range.mp hidx0, h⟩⟩
      rw [← Finset.sum_filter, this, Finset.sum_singleton]
    · rw [if_neg hb]
      refine Finset.sum_eq_zero (fun j _ => by rw [if_neg (fun h => hb h.2)])
  rw [hdelta]
  split_ifs <;> ring

private theorem count_flatMap_replicate {l : List ℕ} (hl : l.Nodup) (f : ℕ → ℕ) (x : ℕ) :
    (l.flatMap (fun idx => List.replicate (f idx) idx)).count x =
      if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.count_append, ih hl.2, List.count_replicate]
    split_ifs with h1 <;> simp_all

theorem checkCycleCertAux_sound (L : ℕ) (d masks : List ℕ) (checkLeaf : Bool)
    (needDrop : Bool) (cert : CycleCert) (rows : List CycleRow) (allowed : List (ℕ × ℕ))
    (picked : List ℕ) (origCnt cnt : ℕ → ℕ)
    (hinv : ∀ j, cnt j + picked.count j = origCnt j)
    (hnonzero : ∀ j, origCnt j ≠ 0 → j ∈ Finset.range masks.length)
    (hrow0 : rows ≠ [] → (rows.head!).kind = .all ∧ (rows.head!).eq = true)
    (hR : RowsRealized L masks rows allowed cnt)
    (hchk : checkCycleCertAux L d masks checkLeaf needDrop cert rows allowed picked = true) :
    checkLeaf = true ∧ d = List.replicate L 9 ∧
      ∃ rev shift,
        ((List.range masks.length).flatMap (fun idx => List.replicate (origCnt idx)
          (applyDihedralMask L rev shift (masks.getD idx 0)))).Perm (targetMasks L) := by
  induction cert generalizing needDrop rows allowed picked cnt with
  | negRow r =>
    dsimp only [checkCycleCertAux] at hchk
    cases hr : rows[r]? with
    | none => simp [hr] at hchk
    | some row =>
      simp only [hr, decide_eq_true_eq] at hchk
      have hmem : row ∈ rows := List.mem_of_getElem? hr
      have hnn := rowSum_nonneg L masks row.kind cnt
      have hle := hR.2.2 row hmem
      cases he : row.eq
      · have := hle.2 he; omega
      · have := hle.1 he; omega
  | emptyEq r =>
    dsimp only [checkCycleCertAux] at hchk
    let alw := if needDrop then dropZeroRows L rows allowed else allowed
    have hR' : RowsRealized L masks rows alw cnt := by
      dsimp only [alw]; split_ifs
      · exact dropZeroRows_realized hR
      · exact hR
    cases hr : rows[r]? with
    | none => simp [hr] at hchk
    | some row =>
      simp only [hr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.not_eq_true'] at hchk
      have hmem : row ∈ rows := List.mem_of_getElem? hr
      have hsum0 : rowSum L masks row.kind cnt = 0 := by
        unfold rowSum
        refine Finset.sum_eq_zero (fun idx hidx => ?_)
        by_cases ha : (idx, masks.getD idx 0) ∈ alw
        · have hf := hchk.2 _ ha; dsimp only at hf; rw [if_neg (by rw [hf]; simp)]
        · have h0 : cnt idx = 0 := hR'.2.1 idx hidx (fun m hm => by
            have hmeq := (hR'.1 (idx, m) hm).2
            dsimp only at hmeq
            subst hmeq
            exact ha hm)
          simp [h0]
      have hsumEq := (hR'.2.2 row hmem).1 hchk.1.1
      omega
  | farkas y =>
    dsimp only [checkCycleCertAux] at hchk
    let alw := if needDrop then dropZeroRows L rows allowed else allowed
    have hR' : RowsRealized L masks rows alw cnt := by
      dsimp only [alw]; split_ifs
      · exact dropZeroRows_realized hR
      · exact hR
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
    have hle := listSumRowCounts_le_rhs rows y cnt hchk.1.1 hR'.2.2
    have heq := listSumRowCounts_eq_col (L := L) (masks := masks) rows y cnt
    have hge : 0 ≤ listSumRowCounts L masks rows y cnt := by
      rw [heq]
      refine Finset.sum_nonneg (fun idx hidx => ?_)
      by_cases ha : (idx, masks.getD idx 0) ∈ alw
      · have hact : pairsSumCol L (masks.getD idx 0) (activePairs rows y) =
            listSumCol L (masks.getD idx 0) rows y := pairsSumCol_activePairs ..
        exact mul_nonneg (Int.natCast_nonneg _) (hact ▸ hchk.2 _ ha)
      · have h0 : cnt idx = 0 := hR'.2.1 idx hidx (fun m hm => by
          have hmeq := (hR'.1 (idx, m) hm).2
          dsimp only at hmeq
          subst hmeq
          exact ha hm)
        rw [h0]; simp
    omega
  | branch idx left right ihL ihR =>
    dsimp only [checkCycleCertAux] at hchk
    let alw := if needDrop then dropZeroRows L rows allowed else allowed
    have hR' : RowsRealized L masks rows alw cnt := by
      dsimp only [alw]; split_ifs
      · exact dropZeroRows_realized hR
      · exact hR
    simp only [Bool.and_eq_true] at hchk
    by_cases hc : cnt idx = 0
    · refine ihL false rows (alw.filter (fun p => p.1 != idx)) picked cnt
        hinv hrow0 ?_ hchk.1
      refine ⟨?_, ?_, hR'.2.2⟩
      · intro p hp
        rw [List.mem_filter] at hp
        exact hR'.1 p hp.1
      · intro j hj hnot
        by_cases hji : j = idx
        · subst hji; exact hc
        · refine hR'.2.1 j hj (fun m hm => ?_)
          exact hnot m (List.mem_filter.mpr ⟨hm, bne_iff_ne.mpr hji⟩)
    · have hpos : 1 ≤ cnt idx := Nat.pos_of_ne_zero hc
      have hidx_range : idx ∈ Finset.range masks.length := by
        have horig : origCnt idx ≠ 0 := by
          have := hinv idx; omega
        exact hnonzero idx horig
      let cnt' : ℕ → ℕ := fun j => if j = idx then cnt j - 1 else cnt j
      let m := masks.getD idx 0
      let rowsRight := rows.map fun row =>
        if row.kind.hit L m then { row with rhs := row.rhs - 1 } else row
      have hinv' : ∀ j, cnt' j + (idx :: picked).count j = origCnt j := by
        intro j
        by_cases hj : j = idx
        · subst hj; simp [cnt']; have := hinv j; omega
        · simp [cnt', hj, Ne.symm hj, hinv j]
      have hrow0' : rowsRight ≠ [] → (rowsRight.head!).kind = .all ∧
          (rowsRight.head!).eq = true := by
        cases rows with
        | nil => simp [rowsRight]
        | cons r0 rs =>
          intro _
          obtain ⟨hk0, he0⟩ := hrow0 (by simp)
          simp only [List.head!_cons] at hk0 he0
          dsimp [rowsRight]
          simp only [List.map_cons, List.head!_cons]
          split_ifs <;> exact ⟨hk0, he0⟩
      have hR_right : RowsRealized L masks rowsRight alw cnt' := by
        refine ⟨hR'.1, ?_, ?_⟩
        · intro j hj hnot
          have h0 := hR'.2.1 j hj hnot
          dsimp [cnt']; split_ifs <;> omega
        · intro row' hmem'
          rw [List.mem_map] at hmem'
          rcases hmem' with ⟨row, hmem, rfl⟩
          have hsub := rowSum_sub_one (L := L) hidx_range row.kind cnt hpos
          have hr := hR'.2.2 row hmem
          dsimp only [m] at hsub ⊢
          by_cases hb : row.kind.hit L (masks.getD idx 0) = true
          · rw [if_pos hb] at hsub ⊢
            constructor
            · intro heq; rw [hsub, hr.1 heq]
            · intro heq; rw [hsub]; linarith [hr.2 heq]
          · rw [if_neg hb] at hsub ⊢
            refine ⟨fun he => ?_, fun he => ?_⟩
            · rw [hsub]; exact hr.1 he
            · rw [hsub]; exact hr.2 he
      exact ihR true rowsRight alw (idx :: picked) cnt' hinv' hrow0' hR_right hchk.2
  | doneTarget rev shift =>
    dsimp only [checkCycleCertAux] at hchk
    cases rows with
    | nil => simp at hchk
    | cons row0 rest =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hleaf, hd_eq⟩, ⟨⟨⟨_, hr0⟩, _⟩, hsort⟩⟩
      refine ⟨hleaf, hd_eq, rev, shift, ?_⟩
      obtain ⟨hk0, he0⟩ := hrow0 (by simp)
      dsimp only [List.head!_cons] at hk0 he0
      have hsum0 : rowSum L masks row0.kind cnt = 0 := by
        rw [(hR.2.2 row0 (List.mem_cons_self ..)).1 he0, hr0]
      have hcnt0 : ∀ idx ∈ Finset.range masks.length, cnt idx = 0 := by
        intro idx hidx
        have hhit : row0.kind.hit L (masks.getD idx 0) = true := by
          rw [hk0]; rfl
        have hle := single_le_rowSum (cnt := cnt) hidx hhit
        omega
      have hcount_picked : ∀ idx, origCnt idx = picked.count idx := by
        intro idx
        by_cases hidx : idx ∈ Finset.range masks.length
        · have := hinv idx; rw [hcnt0 idx hidx, zero_add] at this; exact this.symm
        · have horig : origCnt idx = 0 := by
            by_contra hnz; exact hidx (hnonzero idx hnz)
          have := hinv idx; omega
      have hperm_idx :
          ((List.range masks.length).flatMap (fun idx => List.replicate (origCnt idx) idx)).Perm picked := by
        rw [List.perm_iff_count]
        intro idx
        have hcf := count_flatMap_replicate (l := List.range masks.length) List.nodup_range origCnt idx
        by_cases hlt : idx < masks.length
        · have hmemr : idx ∈ List.range masks.length := List.mem_range.mpr hlt
          simp [hcf, hmemr, hcount_picked idx]
        · have hmemr : idx ∉ List.range masks.length := by simp [List.mem_range, hlt]
          have horig : origCnt idx = 0 := by
            by_contra hnz
            exact hlt (Finset.mem_range.mp (hnonzero idx hnz))
          simp [hcf, hmemr, horig, ← hcount_picked idx]
      let f : ℕ → ℕ := fun idx => applyDihedralMask L rev shift (masks.getD idx 0)
      have hperm_map :
          ((List.range masks.length).flatMap (fun idx => List.replicate (origCnt idx) (f idx))).Perm
            (picked.map f) := by
        have hm := List.Perm.map f hperm_idx
        simpa [List.map_flatMap, List.map_replicate, Function.comp] using hm
      have hsort_perm : (picked.map f).Perm (targetMasks L) := by
        rw [← hsort]
        exact (sortNat_perm (picked.map f)).symm
      exact hperm_map.trans hsort_perm

/-! ## Graph-side bridge from `CycleComponent A S L` -/

def maskOf {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {L : ℕ}
    (C : CycleComponent A S L) (t : Fin 25) : ℕ :=
  (List.finRange L).foldl (fun acc i =>
    if A (C.cyc i) t = 1 then acc ||| (1 <<< i.val) else acc) 0

private theorem testBit_foldl_fin {L : ℕ} (p : Fin L → Bool) :
    ∀ l : List (Fin L), ∀ init idx : ℕ,
      (l.foldl (fun acc i => if p i then acc ||| (1 <<< i.val) else acc) init).testBit idx =
        (init.testBit idx || decide (∃ i ∈ l, i.val = idx ∧ p i = true)) := by
  intro l
  induction l with
  | nil => intro init idx; simp
  | cons a l ih =>
    intro init idx
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases ha : p a = true
    · simp only [ha, ↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hidx : idx = a.val
      · subst hidx; simp [ha]
      · have hne : a.val ≠ idx := fun h => hidx h.symm
        have hb : decide (a.val = idx) = false := decide_eq_false hne
        rw [hb, Bool.or_false]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (h1 | ⟨i, hi, heq, hpi⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨i, Or.inr hi, heq, hpi⟩
        · rintro (h1 | ⟨i, rfl | hi, heq, hpi⟩)
          · exact Or.inl h1
          · exact absurd heq hne
          · exact Or.inr ⟨i, hi, heq, hpi⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      have hpa : ¬ (p a = true) := ha
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (h1 | ⟨i, hi, heq, hpi⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨i, Or.inr hi, heq, hpi⟩
      · rintro (h1 | ⟨i, rfl | hi, heq, hpi⟩)
        · exact Or.inl h1
        · exact absurd hpi hpa
        · exact Or.inr ⟨i, hi, heq, hpi⟩

theorem testBit_maskOf {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {L : ℕ}
    (C : CycleComponent A S L) (t : Fin 25) {i : ℕ} (hi : i < L) :
    (maskOf C t).testBit i = decide (A (C.cyc ⟨i, hi⟩) t = 1) := by
  unfold maskOf
  have h1 := testBit_foldl_fin (L := L) (fun i => decide (A (C.cyc i) t = 1)) (List.finRange L) 0 i
  simp only [decide_eq_true_eq] at h1
  rw [h1]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj, hA⟩
    have hj_eq : j = ⟨i, hi⟩ := Fin.ext hj
    simpa [hj_eq] using hA
  · intro h; exact ⟨⟨i, hi⟩, rfl, h⟩

theorem testBit_maskOf_ge {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {L : ℕ}
    (C : CycleComponent A S L) (t : Fin 25) {i : ℕ} (hi : L ≤ i) :
    (maskOf C t).testBit i = false := by
  unfold maskOf
  have h1 := testBit_foldl_fin (L := L) (fun i => decide (A (C.cyc i) t = 1)) (List.finRange L) 0 i
  simp only [decide_eq_true_eq] at h1
  rw [h1]
  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_false_iff_not]
  rintro ⟨j, _, rfl, _⟩
  exact absurd j.isLt (Nat.not_lt.mpr hi)

theorem maskOf_lt {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {L : ℕ}
    (C : CycleComponent A S L) (t : Fin 25) : maskOf C t < 1 <<< L := by
  rw [Nat.shiftLeft_eq, one_mul]
  unfold maskOf
  have hlt : ∀ l : List (Fin L), ∀ init : ℕ, init < 2 ^ L →
      l.foldl (fun acc i => if A (C.cyc i) t = 1 then acc ||| (1 <<< i.val) else acc) init < 2 ^ L := by
    intro l
    induction l with
    | nil => intro init h0; exact h0
    | cons a l ih =>
      intro init h0
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · refine Nat.or_lt_two_pow h0 ?_
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) a.isLt
      · exact h0
  exact hlt _ 0 (Nat.pow_pos (by omega))

theorem maskOf_dihedral {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {L : ℕ}
    (C : CycleComponent A S L) (rev : Bool) (shift : ℕ) (t : Fin 25) :
    maskOf (dihedralCycle C rev shift) t = applyDihedralMask L rev shift (maskOf C t) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < L
  · rw [testBit_maskOf (dihedralCycle C rev shift) t hi]
    have hL0 : 0 < L := lt_of_le_of_lt (Nat.zero_le i) hi
    have hidx_lt : (if rev then (L - i % L) + shift else i + shift) % L < L := Nat.mod_lt _ hL0
    have hap : (applyDihedralMask L rev shift (maskOf C t)).testBit i =
        (maskOf C t).testBit ((if rev then (L - i % L) + shift else i + shift) % L) := by
      unfold applyDihedralMask
      have hfold := testBit_foldl_or (n := 0)
        (fun k => (maskOf C t).testBit ((if rev then (L - k % L) + shift else k + shift) % L))
        (List.range L) 0 i
      simpa [Nat.zero_testBit, List.mem_range, hi] using hfold
    rw [hap, testBit_maskOf C t hidx_lt]
    simp only [dihedralCycle, dihedralIdx]
  · have hge : L ≤ i := Nat.le_of_not_lt hi
    rw [testBit_maskOf_ge (dihedralCycle C rev shift) t hge]
    unfold applyDihedralMask
    have hfold := testBit_foldl_or (n := 0)
      (fun k => (maskOf C t).testBit ((if rev then (L - k % L) + shift else k + shift) % L))
      (List.range L) 0 i
    simpa [Nat.zero_testBit, List.mem_range, hi] using hfold.symm

def cycleDegList {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {L : ℕ}
    (C : CycleComponent A S L) : List ℕ :=
  (List.range L).map fun i =>
    if hi : i < L then (deg A (C.cyc ⟨i, hi⟩)).toNat else 0

theorem cycleDegList_length {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {L : ℕ}
    (C : CycleComponent A S L) : (cycleDegList C).length = L := by
  simp [cycleDegList]

theorem cycleDegList_getD_eq {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {L : ℕ}
    (h : Avoiding 2 9 A) (C : CycleComponent A S L) {i : ℕ} (hi : i < L) :
    ((cycleDegList C).getD i 0 : ℤ) = deg A (C.cyc ⟨i, hi⟩) := by
  have hget : (cycleDegList C).getD i 0 = (deg A (C.cyc ⟨i, hi⟩)).toNat := by
    simp [cycleDegList, hi]
  rw [hget]
  have hnn : 0 ≤ deg A (C.cyc ⟨i, hi⟩) := by
    unfold deg
    exact Finset.sum_nonneg (fun u _ => entry_nonneg h (C.cyc ⟨i, hi⟩) u)
  exact Int.toNat_of_nonneg hnn

theorem cycleDegList_dihedral {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {L : ℕ}
    (h : Avoiding 2 9 A) (C : CycleComponent A S L) (rev : Bool) (shift : ℕ) :
    cycleDegList (dihedralCycle C rev shift) = applyDihedralDeg L rev shift (cycleDegList C) := by
  apply List.ext_getElem
  · simp [cycleDegList, applyDihedralDeg]
  · intro i h1 h2
    have hi : i < L := by simp [cycleDegList] at h1; exact h1
    have hL0 : 0 < L := lt_of_le_of_lt (Nat.zero_le i) hi
    let j : ℕ := (if rev then (L - i % L) + shift else i + shift) % L
    have hj : j < L := Nat.mod_lt _ hL0
    have hc_eq : (dihedralCycle C rev shift).cyc ⟨i, hi⟩ = C.cyc ⟨j, hj⟩ := by
      dsimp only [dihedralCycle]
      congr 1
    have hg : (cycleDegList C).getD j 0 = (deg A (C.cyc ⟨j, hj⟩)).toNat := by
      simp [cycleDegList, hj]
    simp only [cycleDegList, applyDihedralDeg, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
    change (deg A ((dihedralCycle C rev shift).cyc ⟨i, hi⟩)).toNat = (cycleDegList C).getD j 0
    rw [hc_eq, hg]

theorem findMinCanon_spec (L : ℕ) (d : List ℕ) :
    (findMinCanon L d).1 = applyDihedralDeg L (findMinCanon L d).2.1 (findMinCanon L d).2.2 d := by
  unfold findMinCanon
  have hstep : ∀ opts : List (Bool × ℕ), ∀ init : List ℕ × Bool × ℕ,
      init.1 = applyDihedralDeg L init.2.1 init.2.2 d →
      (opts.foldl (fun acc (sr : Bool × ℕ) => minCanonStep L acc sr.1 sr.2 d) init).1 =
        applyDihedralDeg L
          (opts.foldl (fun acc (sr : Bool × ℕ) => minCanonStep L acc sr.1 sr.2 d) init).2.1
          (opts.foldl (fun acc (sr : Bool × ℕ) => minCanonStep L acc sr.1 sr.2 d) init).2.2 d := by
    intro opts
    induction opts with
    | nil => intro init h0; exact h0
    | cons sr opts ih =>
      intro init h0
      simp only [List.foldl_cons]
      apply ih
      unfold minCanonStep
      dsimp only
      split_ifs <;> simp [h0]
  exact hstep _ _ rfl

private theorem prefixOKAux_of_pair {L : ℕ} (hL : 7 ≤ L) (x : ℕ) :
    ∀ (d0 : ℕ) (xs : List ℕ), (hd0 : 1 ≤ d0) → (hlen : d0 + xs.length ≤ L) →
    (∀ (k : ℕ) (hk : k < xs.length),
      let d := d0 + k
      let dist := min d (L - d)
      dist ≤ 1 ∨ (dist = 2 ∧ 16 ≤ x + xs[k]) ∨ (3 ≤ dist ∧ 15 ≤ x + xs[k])) →
    prefixOKAux L x d0 xs = true := by
  intro d0 xs
  induction xs generalizing d0 with
  | nil => intro _ _ _; rfl
  | cons y ys ih =>
    intro hd0 hlen hcond
    unfold prefixOKAux
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · have hc := hcond 0 (by simp)
      simp only [add_zero, List.getElem_cons_zero] at hc
      have hdl : d0 < L := by simp only [List.length_cons] at hlen; omega
      by_cases h1 : d0 ≤ 1 ∨ d0 = L - 1
      · rw [if_pos (by rcases h1 with h | h <;> [left; right] <;> [exact decide_eq_true h; exact h])]
      · rw [if_neg (by
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or]
          exact ⟨by omega, by omega⟩)]
        by_cases h2 : d0 = 2 ∨ d0 = L - 2
        · have hm2 : min d0 (L - d0) = 2 := by rcases h2 with rfl | rfl <;> omega
          rw [if_pos (by rcases h2 with h | h <;> [left; right] <;> exact h)]
          rw [hm2] at hc
          rcases hc with _ | ⟨_, h16⟩ | _ <;> [omega; exact decide_eq_true h16; omega]
        · have hm3 : 3 ≤ min d0 (L - d0) := by omega
          rw [if_neg (by
            simp only [Bool.or_eq_true, beq_iff_eq, not_or]
            exact ⟨by omega, by omega⟩)]
          rcases hc with _ | _ | ⟨_, h15⟩ <;> [omega; omega; exact decide_eq_true h15]
    · apply ih (d0 + 1) (by omega) (by simp only [List.length_cons] at hlen; omega)
      intro k hk
      have hc := hcond (k + 1) (by simp only [List.length_cons]; omega)
      rw [show d0 + (k + 1) = (d0 + 1) + k by omega] at hc
      exact hc

private theorem mem_goValid {L : ℕ} (hL : 7 ≤ L) :
    ∀ (k : ℕ) (d : List ℕ), (hlen : d.length = k) → (hk : k ≤ L) →
    (∀ x ∈ d, x = 7 ∨ x = 8 ∨ x = 9) →
    (∀ (i j : ℕ) (hi : i < d.length) (hj : j < d.length), i < j →
      let dist := min (j - i) (L - (j - i))
      dist ≤ 1 ∨ (dist = 2 ∧ 16 ≤ d[i] + d[j]) ∨ (3 ≤ dist ∧ 15 ≤ d[i] + d[j])) →
    d ∈ goValid L k := by
  intro k
  induction k with
  | zero =>
    intro d hlen _ _ _
    cases d <;> simp_all [goValid]
  | succ k ih =>
    intro d hlen hk hvals hpair
    cases d with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hxs : xs ∈ goValid L k := ih xs hlen (by omega)
        (fun y hy => hvals y (List.mem_cons_of_mem _ hy))
        (fun i j hi hj hij => by
          have := hpair (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (by omega)
          simpa [Nat.succ_sub_succ] using this)
      have hpref : prefixOKAux L x 1 xs = true := by
        apply prefixOKAux_of_pair hL x 1 xs (le_refl 1) (by omega)
        intro m hm
        have := hpair 0 (m + 1) (by simp) (by simp; omega) (by omega)
        simpa [List.getElem_cons_succ, Nat.add_comm] using this
      have hx_mem : x ∈ ([7, 8, 9] : List ℕ) := by
        rcases hvals x (List.mem_cons_self ..) with rfl | rfl | rfl <;> simp
      unfold goValid
      rw [List.mem_flatMap]
      refine ⟨xs, hxs, List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx_mem, hpref⟩, rfl⟩⟩

theorem mem_allValidCanonDegs (L : ℕ) (hL : 7 ≤ L) {d : List ℕ} (hlen : d.length = L)
    (hmem : ∀ x ∈ d, x = 7 ∨ x = 8 ∨ x = 9) (hp : pairCapOK L d = true) :
    canonDeg L d ∈ allValidCanonDegs L := by
  unfold allValidCanonDegs
  rw [List.mem_eraseDups, List.mem_map]
  refine ⟨d, mem_goValid hL L d hlen (le_refl L) hmem ?_, rfl⟩
  intro i j hi hj hij
  unfold pairCapOK at hp
  rw [List.all_eq_true] at hp
  have hi_mem : i ∈ List.range L := List.mem_range.mpr (hlen ▸ hi)
  have hpj := (List.all_eq_true.mp (hp i hi_mem)) j (by
    rw [List.mem_iff_getElem]
    refine ⟨j - (i + 1), by simp; omega, by simp; omega⟩)
  have hget_i : d.getD i 0 = d[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have hget_j : d.getD j 0 = d[j] := by simp [List.getD_eq_getElem?_getD, hj]
  rw [show L - j + i = L - (j - i) by omega] at hpj
  dsimp only at hpj
  by_cases h1 : min (j - i) (L - (j - i)) ≤ 1
  · exact Or.inl h1
  · rw [if_neg h1] at hpj
    by_cases h2 : min (j - i) (L - (j - i)) = 2
    · rw [if_pos (beq_iff_eq.mpr h2)] at hpj
      rw [decide_eq_true_eq, hget_i, hget_j] at hpj
      exact Or.inr (Or.inl ⟨h2, hpj⟩)
    · have h3 : 3 ≤ min (j - i) (L - (j - i)) := by omega
      rw [if_neg (by simp [beq_false_of_ne h2])] at hpj
      rw [decide_eq_true_eq, hget_i, hget_j] at hpj
      exact Or.inr (Or.inr ⟨h3, hpj⟩)

theorem mem_allowedMasks_cycleComponent {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T)
    (hS : S.card = 10) {L : ℕ} (C : CycleComponent A S L) (t : Fin 25) (ht : t ∈ T) :
    maskOf C t ∈ allowedMasks L (cycleDegList C) := by
  unfold allowedMasks
  rw [List.mem_filter, List.mem_range]
  refine ⟨by simpa [Nat.shiftLeft_eq] using maskOf_lt C t, ?_⟩
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  rw [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  by_cases hd9 : (cycleDegList C).getD i 0 = 9
  · right
    have hd_eq : deg A (C.cyc ⟨i, hi⟩) = 9 := by
      have := cycleDegList_getD_eq h C hi
      omega
    have heq := three_bit_deficit_eq h hroot hS C ⟨i, hi⟩ hd_eq
    dsimp only at heq
    unfold badBit
    simp only [fastBit_eq_testBit]
    have hL0 : 0 < L := lt_of_le_of_lt (Nat.zero_le i) hi
    have hp_eq : (prevL C.hL ⟨i, hi⟩).val = (i + L - 1) % L := by
      dsimp [prevL]
      split_ifs with h0
      · subst h0; simp
      · rw [show i + L - 1 = (i - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have hn_eq : (nextL C.hL ⟨i, hi⟩).val = (i + 1) % L := by
      dsimp [nextL]
      split_ifs with h1
      · exact (Nat.mod_eq_of_lt h1).symm
      · have hi1 : i + 1 = L := by omega
        rw [hi1, Nat.mod_self]
    have hb0 : (maskOf C t).testBit ((i + L - 1) % L) =
        decide (A (C.cyc (prevL C.hL ⟨i, hi⟩)) t = 1) := by
      have hlt : (i + L - 1) % L < L := Nat.mod_lt _ hL0
      rw [testBit_maskOf C t hlt]
      have hf : (⟨(i + L - 1) % L, hlt⟩ : Fin L) = prevL C.hL ⟨i, hi⟩ := Fin.ext hp_eq.symm
      rw [hf]
    have hb1 : (maskOf C t).testBit i = decide (A (C.cyc ⟨i, hi⟩) t = 1) :=
      testBit_maskOf C t hi
    have hb2 : (maskOf C t).testBit ((i + 1) % L) =
        decide (A (C.cyc (nextL C.hL ⟨i, hi⟩)) t = 1) := by
      have hlt : (i + 1) % L < L := Nat.mod_lt _ hL0
      rw [testBit_maskOf C t hlt]
      have hf : (⟨(i + 1) % L, hlt⟩ : Fin L) = nextL C.hL ⟨i, hi⟩ := Fin.ext hn_eq.symm
      rw [hf]
    rw [hb0, hb1, hb2]
    rcases h.binary (C.cyc (prevL C.hL ⟨i, hi⟩)) t with h0p | h1p <;>
      rcases h.binary (C.cyc ⟨i, hi⟩) t with h0c | h1c <;>
      rcases h.binary (C.cyc (nextL C.hL ⟨i, hi⟩)) t with h0n | h1n
    · exfalso
      have hmem : t ∈ T.filter (fun z =>
          A (C.cyc (prevL C.hL ⟨i, hi⟩)) z = 0 ∧ A (C.cyc ⟨i, hi⟩) z = 0 ∧
          A (C.cyc (nextL C.hL ⟨i, hi⟩)) z = 0) :=
        Finset.mem_filter.mpr ⟨ht, h0p, h0c, h0n⟩
      have hpos := Finset.card_pos.mpr ⟨t, hmem⟩
      omega
    · simp [h0p, h0c, h1n]
    · simp [h0p, h1c, h0n]
    · simp [h0p, h1c, h1n]
    · simp [h1p, h0c, h0n]
    · simp [h1p, h0c, h1n]
    · simp [h1p, h1c, h0n]
    · exfalso
      have hmem : t ∈ T.filter (fun z =>
          A (C.cyc (prevL C.hL ⟨i, hi⟩)) z = 1 ∧ A (C.cyc ⟨i, hi⟩) z = 1 ∧
          A (C.cyc (nextL C.hL ⟨i, hi⟩)) z = 1) :=
        Finset.mem_filter.mpr ⟨ht, h1p, h1c, h1n⟩
      have hpos := Finset.card_pos.mpr ⟨t, hmem⟩
      omega
  · exact Or.inl hd9

theorem allowedMasks_nodup (L : ℕ) (d : List ℕ) : (allowedMasks L d).Nodup :=
  List.Nodup.filter _ List.nodup_range

private theorem rowSum_kind_eq_card {A : Fin 25 → Fin 25 → ℤ} {S T : Finset (Fin 25)}
    {L : ℕ} (C : CycleComponent A S L) (masks : List ℕ)
    (hnodup : masks.Nodup) (hcov : ∀ t ∈ T, maskOf C t ∈ masks) (kind : RowKind) :
    rowSum L masks kind
      (fun idx => if idx < masks.length then (T.filter (fun t => maskOf C t = masks.getD idx 0)).card else 0) =
      ((T.filter (fun t => kind.hit L (maskOf C t))).card : ℤ) := by
  unfold rowSum
  have hterm : ∀ idx ∈ Finset.range masks.length,
      (if kind.hit L (masks.getD idx 0) then
        ((if idx < masks.length then (T.filter (fun t => maskOf C t = masks.getD idx 0)).card else 0 : ℕ) : ℤ)
      else 0) =
      if kind.hit L (masks.getD idx 0) = true then
        ((T.filter (fun t => maskOf C t = masks.getD idx 0)).card : ℤ)
      else 0 := by
    intro idx hidx
    have hlt : idx < masks.length := Finset.mem_range.mp hidx
    simp [hlt]
  rw [Finset.sum_congr rfl hterm]
  have hsplit :
      (Finset.range masks.length).biUnion
        (fun idx => if kind.hit L (masks.getD idx 0) = true then T.filter (fun t => maskOf C t = masks.getD idx 0) else ∅) =
      T.filter (fun t => kind.hit L (maskOf C t)) := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨idx, hlt, hp⟩
      split_ifs at hp with hpt
      · rw [Finset.mem_filter] at hp
        exact ⟨hp.1, hp.2 ▸ hpt⟩
      · simp at hp
    · rintro ⟨htT, hpt⟩
      obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp (hcov t htT)
      have hgetd : masks.getD idx 0 = maskOf C t := by simp [hlt, hget]
      refine ⟨idx, hlt, ?_⟩
      split_ifs with hpt'
      · exact Finset.mem_filter.mpr ⟨htT, hgetd.symm⟩
      · exact absurd (hgetd ▸ hpt) hpt'
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range masks.length)
      (fun idx => if kind.hit L (masks.getD idx 0) = true then T.filter (fun t => maskOf C t = masks.getD idx 0) else ∅) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t hti htj
    dsimp only at hti htj
    split_ifs at hti htj with hpi hpj
    · rw [Finset.mem_filter] at hti htj
      have heq : masks[i] = masks[j] := by
        have h1 : masks.getD i 0 = masks[i] := by simp [hi]
        have h2 : masks.getD j 0 = masks[j] := by simp [hj]
        omega
      exact hij ((List.Nodup.getElem_inj_iff hnodup).mp heq)
    all_goals simp at hti htj
  rw [← hsplit, Finset.card_biUnion hdisj]
  push_cast
  refine Finset.sum_congr rfl (fun idx _ => by split_ifs <;> simp)

private theorem pair_mid_of_dist2 {L i j : ℕ} (hL : 7 ≤ L) (hi : i < L) (hj : j < L)
    (hij : i < j) (hd2 : min (j - i) (L - j + i) = 2) :
    let mid : ℕ := if j - i == 2 then i + 1 else (j + 1) % L
    ∃ hmid_lt : mid < L,
      (⟨i, hi⟩ = prevL hL ⟨mid, hmid_lt⟩ ∧ ⟨j, hj⟩ = nextL hL ⟨mid, hmid_lt⟩) ∨
      (⟨j, hj⟩ = prevL hL ⟨mid, hmid_lt⟩ ∧ ⟨i, hi⟩ = nextL hL ⟨mid, hmid_lt⟩) := by
  intro mid
  have hd2_cases : (j - i = 2 ∧ j - i ≤ L - j + i) ∨ (L - j + i = 2 ∧ L - j + i < j - i) := by
    by_cases hle : j - i ≤ L - j + i
    · left; exact ⟨by rw [Nat.min_eq_left hle] at hd2; exact hd2, hle⟩
    · right; exact ⟨by rw [Nat.min_eq_right (by omega)] at hd2; exact hd2, by omega⟩
  have hmid_lt : mid < L := by
    dsimp [mid]; split_ifs with hji
    · simp only [beq_iff_eq] at hji; omega
    · exact Nat.mod_lt _ (by omega)
  refine ⟨hmid_lt, ?_⟩
  rcases hd2_cases with ⟨h2, _⟩ | ⟨h2, _⟩
  · left
    have hji : (j - i == 2) = true := beq_iff_eq.mpr h2
    have hm_lt : i + 1 < L := by omega
    have hme : (⟨mid, hmid_lt⟩ : Fin L) = ⟨i + 1, hm_lt⟩ := by
      apply Fin.ext; simp [mid, hji]
    rw [hme]
    constructor <;> apply Fin.ext <;>
      (dsimp [prevL, nextL]; try split_ifs) <;> omega
  · right
    have hji : (j - i == 2) = false := beq_false_of_ne (by omega)
    by_cases hjL : j + 1 = L
    · have hm_lt : 0 < L := by omega
      have hme : (⟨mid, hmid_lt⟩ : Fin L) = ⟨0, hm_lt⟩ := by
        apply Fin.ext; simp [mid, hji, hjL]
      rw [hme]
      constructor <;> apply Fin.ext <;>
        (dsimp [prevL, nextL]; try split_ifs) <;> omega
    · have hm_lt : j + 1 < L := by omega
      have hme : (⟨mid, hmid_lt⟩ : Fin L) = ⟨j + 1, hm_lt⟩ := by
        apply Fin.ext; simp [mid, hji, Nat.mod_eq_of_lt hm_lt]
      rw [hme]
      constructor <;> apply Fin.ext <;>
        (dsimp [prevL, nextL]; try split_ifs) <;> omega

theorem rowsRealized_cycleComponent {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T)
    (hS : S.card = 10) {L : ℕ} (C : CycleComponent A S L) :
    let d := cycleDegList C
    let masks := allowedMasks L d
    let cnt := fun idx => if idx < masks.length then
      (T.filter (fun t => maskOf C t = masks.getD idx 0)).card else 0
    RowsRealized L masks (buildCycleRows L d) ((List.range masks.length).zip masks) cnt := by
  intro d masks cnt
  have hcov : ∀ t ∈ T, maskOf C t ∈ masks := mem_allowedMasks_cycleComponent h hroot hS C
  have hnodup : masks.Nodup := allowedMasks_nodup L d
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
    have hkl : k < (List.range masks.length).length ∧ k < masks.length := by
      rw [List.length_zip] at hk; exact Nat.lt_min.mp hk
    rw [List.getElem_zip, List.getElem_range] at hget
    rw [← hget]
    exact ⟨hkl.2, by simp [hkl.2]⟩
  · intro idx hidx hnot
    have hlt : idx < masks.length := Finset.mem_range.mp hidx
    have hmem : (idx, masks[idx]) ∈ (List.range masks.length).zip masks := by
      refine List.mem_iff_getElem.mpr ⟨idx, by rw [List.length_zip]; simp [hlt], ?_⟩
      rw [List.getElem_zip, List.getElem_range]
    exact absurd hmem (hnot masks[idx])
  · intro row hmem
    unfold buildCycleRows at hmem
    dsimp only at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | hdeg) | hpair) | hbad
    · -- row0
      refine ⟨fun _ => ?_, fun hf => by cases hf⟩
      rw [rowSum_kind_eq_card C masks hnodup hcov]
      simp [RowKind.hit, card_T_eq_14 hroot hS]
    · -- degRows
      rw [List.mem_map] at hdeg
      rcases hdeg with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      refine ⟨fun _ => ?_, fun hf => by cases hf⟩
      rw [rowSum_kind_eq_card C masks hnodup hcov]
      have hfilt : T.filter (fun t => (RowKind.bit i).hit L (maskOf C t)) =
          extNbrs A T (C.cyc ⟨i, hi⟩) := by
        ext t; simp [RowKind.hit, fastBit_eq_testBit, extNbrs, testBit_maskOf C t hi]
      rw [hfilt, extNbrs_card_cycle h hroot C ⟨i, hi⟩, cycleDegList_getD_eq h C hi]
    · -- pairRows
      unfold buildPairRows at hpair
      rw [List.mem_flatMap] at hpair
      rcases hpair with ⟨i, hi, hpairj⟩
      rw [List.mem_range] at hi
      rw [List.mem_map] at hpairj
      rcases hpairj with ⟨j, hj, rfl⟩
      have hj_lt : j < L := List.mem_range.mp (List.mem_of_mem_drop hj)
      have hij : i < j := by
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hj
        simp only [List.length_drop, List.length_range] at hk
        simp only [List.getElem_drop, List.getElem_range] at hget
        omega
      have hne : (⟨i, hi⟩ : Fin L) ≠ ⟨j, hj_lt⟩ := fun he => by
        have hv : i = j := congrArg Fin.val he
        omega
      have hfilt : T.filter (fun t => (RowKind.pair i j).hit L (maskOf C t)) =
          extNbrs A T (C.cyc ⟨i, hi⟩) ∩ extNbrs A T (C.cyc ⟨j, hj_lt⟩) := by
        ext t; simp only [RowKind.hit, fastBit_eq_testBit, Finset.mem_filter, Finset.mem_inter,
          extNbrs, Bool.and_eq_true, testBit_maskOf C t hi, testBit_maskOf C t hj_lt,
          decide_eq_true_eq]; tauto
      have hsum : rowSum L masks (.pair i j) cnt =
          (extCommon A T (C.cyc ⟨i, hi⟩) (C.cyc ⟨j, hj_lt⟩) : ℤ) := by
        rw [rowSum_kind_eq_card C masks hnodup hcov, hfilt]
        rfl
      have hL7 := C.hL
      have hdi := cycleDegList_getD_eq h C hi
      have hdj := cycleDegList_getD_eq h C hj_lt
      by_cases hd1 : min (j - i) (L - j + i) = 1
      · have hd1_bool : (min (j - i) (L - j + i) == 1) = true := beq_iff_eq.mpr hd1
        rw [if_pos hd1_bool]
        have hd1_cases : (j - i = 1 ∧ j - i ≤ L - j + i) ∨ (L - j + i = 1 ∧ L - j + i < j - i) := by
          by_cases hle : j - i ≤ L - j + i
          · left; exact ⟨by rw [Nat.min_eq_left hle] at hd1; exact hd1, hle⟩
          · right; exact ⟨by rw [Nat.min_eq_right (by omega)] at hd1; exact hd1, by omega⟩
        have hadj1 : A (C.cyc ⟨i, hi⟩) (C.cyc ⟨j, hj_lt⟩) = 1 := by
          apply (C.adjS ⟨i, hi⟩ (C.cyc ⟨j, hj_lt⟩) (C.memS _)).mpr
          rcases hd1_cases with ⟨h1, _⟩ | ⟨h1, _⟩
          · right; congr 1; apply Fin.ext; simp only [nextL, Fin.val_mk]; split_ifs <;> omega
          · left; congr 1; apply Fin.ext; simp only [prevL, Fin.val_mk]; split_ifs <;> omega
        rw [hsum]
        refine ⟨?_, ?_⟩
        · intro heq
          simp only [Bool.or_eq_true, beq_iff_eq] at heq
          rcases heq with h9 | h9
          · have hd9 : deg A (C.cyc ⟨i, hi⟩) = 9 := by rw [← hdi, h9]; norm_num
            have h3 := three_bit_deficit_eq h hroot hS C ⟨i, hi⟩ hd9
            dsimp only at h3
            rcases hd1_cases with ⟨h1, _⟩ | ⟨h1, _⟩
            · have hj_eq : (⟨j, hj_lt⟩ : Fin L) = nextL C.hL ⟨i, hi⟩ := by
                apply Fin.ext; simp only [nextL, Fin.val_mk]; split_ifs <;> omega
              rw [hj_eq]; exact h3.2.2.2.1
            · have hj_eq : (⟨j, hj_lt⟩ : Fin L) = prevL C.hL ⟨i, hi⟩ := by
                apply Fin.ext; simp only [prevL, Fin.val_mk]; split_ifs <;> omega
              rw [hj_eq]
              unfold extCommon at h3 ⊢
              rw [Finset.inter_comm]
              exact h3.2.2.1
          · have hd9 : deg A (C.cyc ⟨j, hj_lt⟩) = 9 := by rw [← hdj, h9]; norm_num
            have h3 := three_bit_deficit_eq h hroot hS C ⟨j, hj_lt⟩ hd9
            dsimp only at h3
            rcases hd1_cases with ⟨h1, _⟩ | ⟨h1, _⟩
            · have hi_eq : (⟨i, hi⟩ : Fin L) = prevL C.hL ⟨j, hj_lt⟩ := by
                apply Fin.ext; simp only [prevL, Fin.val_mk]; split_ifs <;> omega
              rw [hi_eq]; exact h3.2.2.1
            · have hi_eq : (⟨i, hi⟩ : Fin L) = nextL C.hL ⟨j, hj_lt⟩ := by
                apply Fin.ext; simp only [nextL, Fin.val_mk]; split_ifs <;> omega
              rw [hi_eq]
              unfold extCommon at h3 ⊢
              rw [Finset.inter_comm]
              exact h3.2.2.2.1
        · intro _
          exact cycle_extCommon_adj_le h hroot C hadj1
      · have hd1_bool : (min (j - i) (L - j + i) == 1) = false := beq_false_of_ne hd1
        rw [if_neg (by simp [hd1_bool])]
        have hblue : A (C.cyc ⟨i, hi⟩) (C.cyc ⟨j, hj_lt⟩) = 0 := by
          rcases h.binary (C.cyc ⟨i, hi⟩) (C.cyc ⟨j, hj_lt⟩) with h0 | h1
          · exact h0
          · exfalso
            have hmem := (C.adjS ⟨i, hi⟩ (C.cyc ⟨j, hj_lt⟩) (C.memS _)).mp h1
            rcases hmem with hp | hn
            · have := congrArg Fin.val (C.inj hp); dsimp [prevL] at this; split_ifs at this <;> omega
            · have := congrArg Fin.val (C.inj hn); dsimp [nextL] at this; split_ifs at this <;> omega
        rw [hsum]
        by_cases hd2 : min (j - i) (L - j + i) = 2
        · have hd2_bool : (min (j - i) (L - j + i) == 2) = true := beq_iff_eq.mpr hd2
          simp only [hd2_bool, ↓reduceIte, Bool.true_and]
          obtain ⟨hmid_lt, hpair_mid⟩ := pair_mid_of_dist2 C.hL hi hj_lt hij hd2
          let mid : ℕ := if j - i == 2 then i + 1 else (j + 1) % L
          change (⟨i, hi⟩ = prevL C.hL ⟨mid, hmid_lt⟩ ∧ ⟨j, hj_lt⟩ = nextL C.hL ⟨mid, hmid_lt⟩) ∨
              (⟨j, hj_lt⟩ = prevL C.hL ⟨mid, hmid_lt⟩ ∧ ⟨i, hi⟩ = nextL C.hL ⟨mid, hmid_lt⟩) at hpair_mid
          have hdim : A (C.cyc ⟨i, hi⟩) (C.cyc ⟨mid, hmid_lt⟩) = 1 := by
            apply (C.adjS ⟨i, hi⟩ _ (C.memS _)).mpr
            rcases hpair_mid with ⟨hi_eq, _⟩ | ⟨_, hi_eq⟩
            · right; rw [hi_eq, nextL_prevL]
            · left; rw [hi_eq, prevL_nextL]
          have hdmj : A (C.cyc ⟨mid, hmid_lt⟩) (C.cyc ⟨j, hj_lt⟩) = 1 := by
            apply (C.adjS ⟨mid, hmid_lt⟩ _ (C.memS _)).mpr
            rcases hpair_mid with ⟨_, hj_eq⟩ | ⟨hj_eq, _⟩
            · right; exact congrArg C.cyc hj_eq
            · left; exact congrArg C.cyc hj_eq
          refine ⟨?_, ?_⟩
          · intro heq
            rw [beq_iff_eq] at heq
            have hmd := cycleDegList_getD_eq h C hmid_lt
            have hd9 : deg A (C.cyc ⟨mid, hmid_lt⟩) = 9 := by rw [← hmd, heq]; norm_num
            have h3 := three_bit_deficit_eq h hroot hS C ⟨mid, hmid_lt⟩ hd9
            dsimp only at h3
            have h3m := h3.2.2.2.2
            rcases hpair_mid with ⟨hi_eq, hj_eq⟩ | ⟨hj_eq, hi_eq⟩
            · rw [← hi_eq, ← hj_eq] at h3m
              rw [h3m, hdi, hdj]; ring
            · rw [← hi_eq, ← hj_eq] at h3m
              have hcomm : extCommon A T (C.cyc ⟨i, hi⟩) (C.cyc ⟨j, hj_lt⟩) =
                  extCommon A T (C.cyc ⟨j, hj_lt⟩) (C.cyc ⟨i, hi⟩) := by
                unfold extCommon; rw [Finset.inter_comm]
              rw [hcomm, h3m, hdi, hdj]; ring
          · intro _
            have hle := cycle_extCommon_dist2_le h hroot C hne hblue hdim hdmj
            rw [hdi, hdj]; linarith
        · have hd2_bool : (min (j - i) (L - j + i) == 2) = false := beq_false_of_ne hd2
          simp only [hd2_bool, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          refine ⟨(fun hf => by cases hf), fun _ => ?_⟩
          have hle := cycle_extCommon_nonadj_le h hroot C hne hblue
          rw [hdi, hdj]; linarith
    · -- badRows
      rw [List.mem_map] at hbad
      rcases hbad with ⟨i, hi, rfl⟩
      rw [List.mem_filter, List.mem_range] at hi
      refine ⟨(fun hf => by cases hf), fun _ => ?_⟩
      rw [rowSum_kind_eq_card C masks hnodup hcov]
      have h3 := (three_bit_deficit_ineq h hroot hS C ⟨i, hi.1⟩).1
      have hf : (prevL C.hL ⟨i, hi.1⟩).val = (i + L - 1) % L := by
        dsimp [prevL]
        split_ifs with h0
        · subst h0; simp
        · rw [show i + L - 1 = (i - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      have hn : (nextL C.hL ⟨i, hi.1⟩).val = (i + 1) % L := by
        dsimp [nextL]
        split_ifs with h1
        · exact (Nat.mod_eq_of_lt h1).symm
        · have hi1 : i + 1 = L := by omega
          rw [hi1, Nat.mod_self]
      have hL0 : 0 < L := lt_of_le_of_lt (Nat.zero_le i) hi.1
      have hfilt : T.filter (fun t => (RowKind.bad i).hit L (maskOf C t)) =
          T.filter (fun t => A (C.cyc (prevL C.hL ⟨i, hi.1⟩)) t = 0 ∧
            A (C.cyc ⟨i, hi.1⟩) t = 0 ∧ A (C.cyc (nextL C.hL ⟨i, hi.1⟩)) t = 0) ∪
          T.filter (fun t => A (C.cyc (prevL C.hL ⟨i, hi.1⟩)) t = 1 ∧
            A (C.cyc ⟨i, hi.1⟩) t = 1 ∧ A (C.cyc (nextL C.hL ⟨i, hi.1⟩)) t = 1) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_union]
        have hb0 : (maskOf C t).testBit ((i + L - 1) % L) =
            decide (A (C.cyc (prevL C.hL ⟨i, hi.1⟩)) t = 1) := by
          have hlt := Nat.mod_lt (i + L - 1) hL0
          rw [testBit_maskOf C t hlt]
          have hfin : (⟨(i + L - 1) % L, hlt⟩ : Fin L) = prevL C.hL ⟨i, hi.1⟩ := Fin.ext hf.symm
          rw [hfin]
        have hb1 : (maskOf C t).testBit i = decide (A (C.cyc ⟨i, hi.1⟩) t = 1) :=
          testBit_maskOf C t hi.1
        have hb2 : (maskOf C t).testBit ((i + 1) % L) =
            decide (A (C.cyc (nextL C.hL ⟨i, hi.1⟩)) t = 1) := by
          have hlt := Nat.mod_lt (i + 1) hL0
          rw [testBit_maskOf C t hlt]
          have hfin : (⟨(i + 1) % L, hlt⟩ : Fin L) = nextL C.hL ⟨i, hi.1⟩ := Fin.ext hn.symm
          rw [hfin]
        unfold RowKind.hit badBit
        simp only [fastBit_eq_testBit]
        rw [hb0, hb1, hb2]
        rcases h.binary (C.cyc (prevL C.hL ⟨i, hi.1⟩)) t with a0 | a1 <;>
          rcases h.binary (C.cyc ⟨i, hi.1⟩) t with b0 | b1 <;>
          rcases h.binary (C.cyc (nextL C.hL ⟨i, hi.1⟩)) t with c0 | c1 <;>
          simp [*]
      have hdisj : Disjoint
          (T.filter (fun t => A (C.cyc (prevL C.hL ⟨i, hi.1⟩)) t = 0 ∧
            A (C.cyc ⟨i, hi.1⟩) t = 0 ∧ A (C.cyc (nextL C.hL ⟨i, hi.1⟩)) t = 0))
          (T.filter (fun t => A (C.cyc (prevL C.hL ⟨i, hi.1⟩)) t = 1 ∧
            A (C.cyc ⟨i, hi.1⟩) t = 1 ∧ A (C.cyc (nextL C.hL ⟨i, hi.1⟩)) t = 1)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_filter] at ht1 ht2
        omega
      rw [hfilt, Finset.card_union_of_disjoint hdisj]
      have hdi := cycleDegList_getD_eq h C hi.1
      push_cast
      linarith

private theorem row0_buildCycleRows (L : ℕ) (d : List ℕ) :
    (buildCycleRows L d) ≠ [] ∧
      ((buildCycleRows L d).head!).kind = .all ∧
      ((buildCycleRows L d).head!).eq = true := by
  unfold buildCycleRows
  simp

theorem pairCapOK_cycleComponent {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hroot : RootedSetup A r S T)
    (hS : S.card = 10) {L : ℕ} (C : CycleComponent A S L) :
    pairCapOK L (cycleDegList C) = true := by
  have hR := rowsRealized_cycleComponent h hroot hS C
  unfold pairCapOK
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  rw [List.all_eq_true]
  intro j hj
  have hj_lt : j < L := List.mem_range.mp (List.mem_of_mem_drop hj)
  have hij : i < j := by
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hj
    simp only [List.length_drop, List.length_range] at hk
    simp only [List.getElem_drop, List.getElem_range] at hget
    omega
  have hne : (⟨i, hi⟩ : Fin L) ≠ ⟨j, hj_lt⟩ := fun he => by
    have hv : i = j := congrArg Fin.val he; omega
  have hdi := cycleDegList_getD_eq h C hi
  have hdj := cycleDegList_getD_eq h C hj_lt
  by_cases h1 : min (j - i) (L - j + i) ≤ 1
  · simp [h1]
  · rw [if_neg h1]
    have hblue : A (C.cyc ⟨i, hi⟩) (C.cyc ⟨j, hj_lt⟩) = 0 := by
      rcases h.binary (C.cyc ⟨i, hi⟩) (C.cyc ⟨j, hj_lt⟩) with h0 | hred
      · exact h0
      · exfalso
        have hmem := (C.adjS ⟨i, hi⟩ (C.cyc ⟨j, hj_lt⟩) (C.memS _)).mp hred
        rcases hmem with hp | hn
        · have := congrArg Fin.val (C.inj hp); dsimp [prevL] at this; split_ifs at this <;> omega
        · have := congrArg Fin.val (C.inj hn); dsimp [nextL] at this; split_ifs at this <;> omega
    by_cases h2 : min (j - i) (L - j + i) = 2
    · have h2b : (min (j - i) (L - j + i) == 2) = true := beq_iff_eq.mpr h2
      rw [if_pos h2b, decide_eq_true_eq]
      obtain ⟨hmid_lt, hpair_mid⟩ := pair_mid_of_dist2 C.hL hi hj_lt hij h2
      let mid : ℕ := if j - i == 2 then i + 1 else (j + 1) % L
      change (⟨i, hi⟩ = prevL C.hL ⟨mid, hmid_lt⟩ ∧ ⟨j, hj_lt⟩ = nextL C.hL ⟨mid, hmid_lt⟩) ∨
          (⟨j, hj_lt⟩ = prevL C.hL ⟨mid, hmid_lt⟩ ∧ ⟨i, hi⟩ = nextL C.hL ⟨mid, hmid_lt⟩) at hpair_mid
      have hdim : A (C.cyc ⟨i, hi⟩) (C.cyc ⟨mid, hmid_lt⟩) = 1 := by
        apply (C.adjS ⟨i, hi⟩ _ (C.memS _)).mpr
        rcases hpair_mid with ⟨hi_eq, _⟩ | ⟨_, hi_eq⟩
        · right; rw [hi_eq, nextL_prevL]
        · left; rw [hi_eq, prevL_nextL]
      have hdmj : A (C.cyc ⟨mid, hmid_lt⟩) (C.cyc ⟨j, hj_lt⟩) = 1 := by
        apply (C.adjS ⟨mid, hmid_lt⟩ _ (C.memS _)).mpr
        rcases hpair_mid with ⟨_, hj_eq⟩ | ⟨hj_eq, _⟩
        · right; exact congrArg C.cyc hj_eq
        · left; exact congrArg C.cyc hj_eq
      have hle := cycle_extCommon_dist2_le h hroot C hne hblue hdim hdmj
      omega
    · have h2b : (min (j - i) (L - j + i) == 2) = false := beq_false_of_ne h2
      rw [if_neg (by simp [h2b]), decide_eq_true_eq]
      have hle := cycle_extCommon_nonadj_le h hroot C hne hblue
      omega

theorem exclude_of_cycleCerts {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10) (hroot : RootedSetup A r S T)
    (hS : S.card = 10) {L : ℕ} (C : CycleComponent A S L)
    (hcerts : ∀ d ∈ allValidCanonDegs L, ∃ cert : CycleCert, checkCycleCert L d false cert = true) :
    False := by
  have hmc := findMinCanon_spec L (cycleDegList C)
  let rev1 := (findMinCanon L (cycleDegList C)).2.1
  let shift1 := (findMinCanon L (cycleDegList C)).2.2
  let C1 := dihedralCycle C rev1 shift1
  have hd_eq : cycleDegList C1 = canonDeg L (cycleDegList C) := by
    rw [cycleDegList_dihedral h C rev1 shift1]
    exact hmc.symm
  have hlen : (cycleDegList C).length = L := cycleDegList_length C
  have hvals : ∀ x ∈ cycleDegList C, x = 7 ∨ x = 8 ∨ x = 9 := by
    intro x hx
    unfold cycleDegList at hx
    rw [List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    simp only [hi, ↓reduceDIte]
    have hlo := minimum_degree_ge_seven_of_cap A h hmax (C.cyc ⟨i, hi⟩)
    have hhi := cycle_deg_le_nine h hroot hS C ⟨i, hi⟩
    omega
  have hp : pairCapOK L (cycleDegList C) = true := pairCapOK_cycleComponent h hroot hS C
  have hmem : cycleDegList C1 ∈ allValidCanonDegs L := by
    rw [hd_eq]; exact mem_allValidCanonDegs L C.hL hlen hvals hp
  obtain ⟨cert, hchk⟩ := hcerts _ hmem
  let masks := allowedMasks L (cycleDegList C1)
  let cnt := fun idx => if idx < masks.length then
    (T.filter (fun t => maskOf C1 t = masks.getD idx 0)).card else 0
  have hR := rowsRealized_cycleComponent h hroot hS C1
  have hres := checkCycleCertAux_sound L (cycleDegList C1) masks false true cert
    (buildCycleRows L (cycleDegList C1)) ((List.range masks.length).zip masks) [] cnt cnt
    (fun j => by simp)
    (fun j hj => by
      by_contra hnot
      rw [Finset.mem_range] at hnot
      exact hj (by simp [cnt, Nat.not_lt.mp hnot]))
    (fun _ => (row0_buildCycleRows L (cycleDegList C1)).2)
    hR hchk
  cases hres.1

private theorem count_flatMap_replicate_map {l : List ℕ} (hl : l.Nodup) (g : ℕ → ℕ)
    (f : ℕ → ℕ) (x : ℕ) :
    (l.flatMap (fun idx => List.replicate (g idx) (f idx))).count x =
      ∑ idx ∈ l.toFinset, if f idx = x then g idx else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.count_append, ih hl.2, List.count_replicate,
      List.toFinset_cons, Finset.sum_insert (by simp [hl.1])]
    by_cases hfa : f a = x
    · simp [hfa]
    · have hbeq : (x == f a) = false := beq_false_of_ne (Ne.symm hfa)
      simp [hfa, hbeq]

private theorem perm_of_map_perm {α β : Type*} [DecidableEq α] [DecidableEq β]
    {l : List α} {m : List β} {g : α → β} (hp : (l.map g).Perm m) :
    ∃ l' : List α, l'.Perm l ∧ l'.map g = m := by
  induction m generalizing l with
  | nil =>
    have h0 := List.Perm.length_eq hp
    simp only [List.length_map, List.length_nil] at h0
    have hl : l = [] := List.eq_nil_of_length_eq_zero h0
    subst hl
    exact ⟨[], List.Perm.refl _, rfl⟩
  | cons y ms ih =>
    have hym : y ∈ l.map g := hp.symm.subset (List.mem_cons_self ..)
    rw [List.mem_map] at hym
    rcases hym with ⟨a, ha, rfl⟩
    have hpe : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
    have hmap : ((l.erase a).map g).Perm ms := by
      have hp' := ((hpe.map g).symm).trans hp
      exact hp'.cons_inv
    obtain ⟨l', hl'p, hl'm⟩ := ih hmap
    exact ⟨a :: l', (List.Perm.cons a hl'p).trans hpe.symm, by simp [hl'm]⟩

theorem forced_target_of_cycleCerts {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10)
    (hroot : RootedSetup A r S T) (hS : S.card = 10) (hT : T.card = 14)
    {L : ℕ} (C : CycleComponent A S L) (htarget : (targetMasks L).length = 14)
    (hcerts : ∀ d ∈ allValidCanonDegs L, ∃ cert : CycleCert, checkCycleCert L d true cert = true) :
    ∃ (C' : CycleComponent A S L) (β : Fin 14 ≃ {z // z ∈ T}),
      (∀ i : Fin L, deg A (C'.cyc i) = 9) ∧
      (∀ z : Fin 14, maskOf C' (β z).1 = (targetMasks L).getD z.val 0) := by
  have hmc := findMinCanon_spec L (cycleDegList C)
  let rev1 := (findMinCanon L (cycleDegList C)).2.1
  let shift1 := (findMinCanon L (cycleDegList C)).2.2
  let C1 := dihedralCycle C rev1 shift1
  have hd_eq : cycleDegList C1 = canonDeg L (cycleDegList C) := by
    rw [cycleDegList_dihedral h C rev1 shift1]
    exact hmc.symm
  have hlen : (cycleDegList C).length = L := cycleDegList_length C
  have hvals : ∀ x ∈ cycleDegList C, x = 7 ∨ x = 8 ∨ x = 9 := by
    intro x hx
    unfold cycleDegList at hx
    rw [List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    simp only [hi, ↓reduceDIte]
    have hlo := minimum_degree_ge_seven_of_cap A h hmax (C.cyc ⟨i, hi⟩)
    have hhi := cycle_deg_le_nine h hroot hS C ⟨i, hi⟩
    omega
  have hp : pairCapOK L (cycleDegList C) = true := pairCapOK_cycleComponent h hroot hS C
  have hmem : cycleDegList C1 ∈ allValidCanonDegs L := by
    rw [hd_eq]; exact mem_allValidCanonDegs L C.hL hlen hvals hp
  obtain ⟨cert, hchk⟩ := hcerts _ hmem
  let masks := allowedMasks L (cycleDegList C1)
  let cnt := fun idx => if idx < masks.length then
    (T.filter (fun t => maskOf C1 t = masks.getD idx 0)).card else 0
  have hR := rowsRealized_cycleComponent h hroot hS C1
  obtain ⟨_, hd9, rev2, shift2, hperm⟩ := checkCycleCertAux_sound L (cycleDegList C1) masks true true
    cert (buildCycleRows L (cycleDegList C1)) ((List.range masks.length).zip masks) [] cnt cnt
    (fun j => by simp)
    (fun j hj => by
      by_contra hnot
      rw [Finset.mem_range] at hnot
      exact hj (by simp [cnt, Nat.not_lt.mp hnot]))
    (fun _ => (row0_buildCycleRows L (cycleDegList C1)).2)
    hR hchk
  let C' := dihedralCycle C1 rev2 shift2
  have hc'deg : ∀ i : Fin L, deg A (C'.cyc i) = 9 := by
    intro i
    have hL0 : 0 < L := lt_of_le_of_lt (by omega) C.hL
    let j : ℕ := (if rev2 then (L - i.val % L) + shift2 else i.val + shift2) % L
    have hj : j < L := Nat.mod_lt _ hL0
    have hget9 : (cycleDegList C1).getD j 0 = 9 := by
      rw [hd9]
      simp [List.getD_eq_getElem?_getD, hj]
    have hde := cycleDegList_getD_eq h C1 hj
    rw [hget9] at hde
    have hcyc_eq : C'.cyc i = C1.cyc ⟨j, hj⟩ := by
      dsimp [C', dihedralCycle]; congr 1
    rw [hcyc_eq]
    simpa using hde.symm
  have hcov : ∀ t ∈ T, maskOf C1 t ∈ masks := mem_allowedMasks_cycleComponent h hroot hS C1
  have hnodup : masks.Nodup := allowedMasks_nodup L (cycleDegList C1)
  let Tlist : List (Fin 25) := T.toList
  have hTlist_nodup : Tlist.Nodup := Finset.nodup_toList T
  have hTlist_len : Tlist.length = 14 := by simp [Tlist, hT]
  have hperm_T : (Tlist.map (fun z => maskOf C' z)).Perm (targetMasks L) := by
    have hEq : (Tlist.map (fun z => maskOf C' z)).Perm
        ((List.range masks.length).flatMap (fun idx =>
          List.replicate (cnt idx) (applyDihedralMask L rev2 shift2 (masks.getD idx 0)))) := by
      rw [List.perm_iff_count]
      intro x
      rw [count_flatMap_replicate_map List.nodup_range]
      have hLHS : (Tlist.map (fun z => maskOf C' z)).count x =
          (T.filter (fun t => maskOf C' t = x)).card := by
        rw [List.count_eq_countP, List.countP_map]
        have hf : (Tlist.countP ((fun x_1 => x_1 == x) ∘ fun z => maskOf C' z)) =
            (Tlist.filter (fun z => maskOf C' z == x)).length := by
          rw [List.countP_eq_length_filter]
          rfl
        rw [hf, ← (Tlist.filter (fun z => maskOf C' z == x)).toFinset_card_of_nodup
          (hTlist_nodup.filter _)]
        congr 1
        ext t
        simp [Tlist]
      have hRHS :
          (∑ idx ∈ (List.range masks.length).toFinset,
            if applyDihedralMask L rev2 shift2 (masks.getD idx 0) = x then cnt idx else 0) =
          (T.filter (fun t => maskOf C' t = x)).card := by
        have hto : (List.range masks.length).toFinset = Finset.range masks.length := by
          ext k; simp
        rw [hto]
        let P := fun idx => if applyDihedralMask L rev2 shift2 (masks.getD idx 0) = x then
          T.filter (fun t => maskOf C1 t = masks.getD idx 0) else ∅
        have hsplit : (Finset.range masks.length).biUnion P = T.filter (fun t => maskOf C' t = x) := by
          ext t
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, P]
          constructor
          · rintro ⟨idx, hlt, hp⟩
            split_ifs at hp with hap
            · rw [Finset.mem_filter] at hp
              refine ⟨hp.1, ?_⟩
              rw [maskOf_dihedral, hp.2, hap]
            · simp at hp
          · rintro ⟨htT, hmt⟩
            obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp (hcov t htT)
            have hgetd : masks.getD idx 0 = maskOf C1 t := by simp [hlt, hget]
            refine ⟨idx, hlt, ?_⟩
            have hap : applyDihedralMask L rev2 shift2 (masks.getD idx 0) = x := by
              rw [hgetd, ← maskOf_dihedral]; exact hmt
            rw [if_pos hap, Finset.mem_filter]
            exact ⟨htT, hgetd.symm⟩
        have hdisj : Set.PairwiseDisjoint ↑(Finset.range masks.length) P := by
          intro i hi j hj hij
          simp only [Finset.coe_range, Set.mem_Iio] at hi hj
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro t hti htj
          dsimp [P] at hti htj
          split_ifs at hti htj with hpi hpj
          · rw [Finset.mem_filter] at hti htj
            have heq : masks[i] = masks[j] := by
              have h1 : masks.getD i 0 = masks[i] := by simp [hi]
              have h2 : masks.getD j 0 = masks[j] := by simp [hj]
              omega
            exact hij ((List.Nodup.getElem_inj_iff hnodup).mp heq)
          all_goals simp at hti htj
        rw [← hsplit, Finset.card_biUnion hdisj]
        refine Finset.sum_congr rfl (fun idx hidx => ?_)
        have hlt : idx < masks.length := Finset.mem_range.mp hidx
        dsimp [P, cnt]
        split_ifs <;> simp [hlt]
      rw [hLHS, hRHS]
    exact hEq.trans hperm
  obtain ⟨l', hl'p, hl'm⟩ := perm_of_map_perm hperm_T
  have hl'_nodup : l'.Nodup := (hl'p.nodup_iff).mpr hTlist_nodup
  have hl'_len : l'.length = 14 := by rw [hl'p.length_eq, hTlist_len]
  refine ⟨C', {
    toFun := fun z => ⟨l'[z.val]'(by omega), by
      have hm : l'[z.val]'(by omega) ∈ Tlist := hl'p.subset (List.getElem_mem _)
      simpa [Tlist] using hm⟩
    invFun := fun y => ⟨l'.idxOf y.1, by
      have hym : y.1 ∈ l' := hl'p.mem_iff.mpr (by simpa [Tlist] using y.2)
      have := List.idxOf_lt_length_iff.mpr hym
      omega⟩
    left_inv := fun z => by
      apply Fin.ext
      exact List.Nodup.idxOf_getElem hl'_nodup z.val (by omega)
    right_inv := fun y => by
      apply Subtype.ext
      have hym : y.1 ∈ l' := hl'p.mem_iff.mpr (by simpa [Tlist] using y.2)
      exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hym)
  }, hc'deg, fun z => ?_⟩
  have hgetm : (l'.map (fun y => maskOf C' y))[z.val]'(by simp [hl'_len]) =
      (targetMasks L)[z.val]'(by omega) := by
    simp [hl'm]
  simp only [List.getElem_map] at hgetm
  simpa [List.getD_eq_getElem?_getD, htarget, z.isLt] using hgetm

#print axioms checkCycleCertAux_sound
#print axioms exclude_of_cycleCerts
#print axioms forced_target_of_cycleCerts

end LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover