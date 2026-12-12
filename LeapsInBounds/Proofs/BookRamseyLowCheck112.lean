module

public import LeapsInBounds.Proofs.BookRamseyLowDecomp112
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

def cfg112 (M : List ℕ) : CapConfig 16 8 where
  M i := M.getD i 0
  minExtDeg := 6
  allowedDeg _ d := decide (d == 9)
  U i _ s :=
    let m := M.getD i 0
    (4 : ℤ) - 2 * (if m.testBit s then 1 else 0) -
      (if m.testBit ((s + 7) % 8) then 1 else 0) -
      (if m.testBit ((s + 1) % 8) then 1 else 0)
  K i j _ _ e :=
    (4 : ℤ) - 2 * (if e then 1 else 0) - (bitCount 8 (M.getD i 0 &&& M.getD j 0) : ℤ)

def initState112 (M : List ℕ) : State 16 where
  A := (List.range 16).map fun i =>
    (List.range 16).foldl (fun acc j =>
      if M.getD i 0 != M.getD j 0 then acc ||| (1 <<< j) else acc) 0
  F := List.replicate 16 0
  D := List.replicate 16 (1 <<< 9)

theorem testBit_initA112_fold (m i j : ℕ) (M : List ℕ) :
    ((List.range m).foldl (fun acc j' =>
      if M.getD i 0 != M.getD j' 0 then acc ||| (1 <<< j') else acc) 0).testBit j =
      (decide (j < m) && (M.getD i 0 != M.getD j 0)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs with hc
      · rw [Nat.testBit_or, ih]
        by_cases hjm : j = m
        · subst hjm
          have h1 : ((1 <<< j : ℕ).testBit j) = true := by
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp
          simp only [h1, hc, Bool.or_true, Nat.lt_succ_self, decide_true, Bool.and_true]
        · have h1 : ((1 <<< m : ℕ).testBit j) = false := by
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [Ne.symm hjm]
          rw [h1, Bool.or_false]
          have hlt : decide (j < m + 1) = decide (j < m) := by
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
          rw [hlt]
      · rw [ih]
        by_cases hjm : j = m
        · subst hjm; simp [List.getD_eq_getElem?_getD] at hc ⊢; exact hc
        · have hlt : decide (j < m + 1) = decide (j < m) := by
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
          rw [hlt]

theorem realized_cfg112 {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hroot : RootPartition A r S T)
    (hu_deg : ∀ u, u ≠ r → deg A u = 9)
    (hSdeg : ∀ t ∈ T, (∑ s ∈ S, A t s) = 3)
    (hTdeg_t : ∀ t ∈ T, ((extNbrs A T t).card : ℤ) = 6)
    {ψ : Fin 8 ≃ {u // u ∈ S}} (hC : C8Labeling A S ψ)
    (β : Fin 16 ≃ {z // z ∈ T})
    (M : List ℕ) (_hMlen : M.length = 16)
    (hM : ∀ z : Fin 16, M.getD z.val 0 = mask8 A ψ (β z).1) :
    Realized (cfg112 M) (fun _ => 9) (fun i j => decide (A (β i).1 (β j).1 = 1)) := by
  have hbinS : ∀ t : Fin 25, ∀ s ∈ S, A t s = 0 ∨ A t s = 1 := fun t s _ => h.binary t s
  have hbinT : ∀ x y : Fin 25, A x y = 0 ∨ A x y = 1 := h.binary
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [h.symm]
  · intro i; simp [h.loopless]
  · intro i; rfl
  · intro i
    change bitCount 8 (M.getD i.val 0) ≤ 9
    rw [hM i, bitCount_mask8 A ψ _ (hSdeg _ (β i).2) (hbinS _)]
    omega
  · intro i
    change 6 ≤ 9 - bitCount 8 (M.getD i.val 0)
    rw [hM i, bitCount_mask8 A ψ _ (hSdeg _ (β i).2) (hbinS _)]
  · intro i
    change (Finset.univ.filter (fun z : Fin 16 => decide (A (β i).1 (β z).1 = 1) = true)).card =
      9 - bitCount 8 (M.getD i.val 0)
    rw [hM i, bitCount_mask8 A ψ _ (hSdeg _ (β i).2) (hbinS _)]
    have hbij : (Finset.univ.filter (fun z : Fin 16 => A (β i).1 (β z).1 = 1)).card =
        (extNbrs A T (β i).1).card := by
      refine Finset.card_bij (fun z _ => (β z).1) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter] at hz
        exact Finset.mem_filter.mpr ⟨(β z).2, hz.2⟩
      · intro z₁ _ z₂ _ he; exact β.injective (Subtype.ext he)
      · intro t ht
        rw [extNbrs, Finset.mem_filter] at ht
        exact ⟨β.symm ⟨t, ht.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ht.2⟩, by simp⟩
    have hi6 := hTdeg_t (β i).1 (β i).2
    simpa [decide_eq_true_eq] using by omega
  · intro i a
    change ((Finset.univ.filter (fun z : Fin 16 =>
        decide (A (β i).1 (β z).1 = 1) = true ∧
          (M.getD z.val 0).testBit a.val = true)).card : ℤ) ≤
      (4 : ℤ) - 2 * (if (M.getD i.val 0).testBit a.val then 1 else 0) -
        (if (M.getD i.val 0).testBit ((a.val + 7) % 8) then 1 else 0) -
        (if (M.getD i.val 0).testBit ((a.val + 1) % 8) then 1 else 0)
    let v := (β i).1
    let w := (ψ a).1
    have hvn : v ≠ r := fun he => hroot.v_not_in_T (he ▸ (β i).2)
    have hwn : w ≠ r := fun he => hroot.v_not_in_S (he ▸ (ψ a).2)
    have hvw_ne : v ≠ w := fun he =>
      (Finset.disjoint_left.mp hroot.disjoint) (ψ a).2 (by change w ∈ T; rw [← he]; exact (β i).2)
    have hpart := sum_partition S T r hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
      (fun u => A v u * A u w)
    have hr0 : A v r * A r w = 0 := by
      rw [(h.symm v r).trans (hroot.blue_in_T v (β i).2), zero_mul]
    have hT_eq : (∑ u ∈ T, A v u * A u w) =
        ((Finset.univ.filter (fun z : Fin 16 =>
          decide (A v (β z).1 = 1) = true ∧
            (M.getD z.val 0).testBit a.val = true)).card : ℤ) := by
      have hcard : (Finset.univ.filter (fun z : Fin 16 =>
          decide (A v (β z).1 = 1) = true ∧ (M.getD z.val 0).testBit a.val = true)).card =
          (T.filter (fun u => A v u = 1 ∧ A u w = 1)).card := by
        refine Finset.card_bij (fun z _ => (β z).1) ?_ ?_ ?_
        · intro z hz
          rw [Finset.mem_filter, decide_eq_true_eq, hM z, testBit_mask8 A ψ _ a, decide_eq_true_eq] at hz
          exact Finset.mem_filter.mpr ⟨(β z).2, hz.2.1, hz.2.2⟩
        · intro z₁ _ z₂ _ he; exact β.injective (Subtype.ext he)
        · intro u hu
          rw [Finset.mem_filter] at hu
          refine ⟨β.symm ⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          simp only [decide_eq_true_eq, hM, testBit_mask8]
          simpa using hu.2
      rw [hcard, Finset.card_filter, Nat.cast_sum]

      refine Finset.sum_congr rfl (fun u _ => ?_)
      rcases hbinT v u with hx | hx <;> rcases hbinT u w with hy | hy <;> simp [hx, hy]
    have hS_eq : (∑ s ∈ S, A v s * A s w) =
        (if (M.getD i.val 0).testBit ((a.val + 7) % 8) then (1 : ℤ) else 0) +
        (if (M.getD i.val 0).testBit ((a.val + 1) % 8) then 1 else 0) := by
      rw [← sum_equiv_finset S ψ (fun s => A v s * A s w)]
      have hterm : ∀ b : Fin 8, A v (ψ b).1 * A (ψ b).1 w =
          if b = next8 a ∨ b = prev8 a then (if A v (ψ b).1 = 1 then (1 : ℤ) else 0) else 0 := by
        intro b
        have hbw : A (ψ b).1 w = 1 ↔ b = next8 a ∨ b = prev8 a := by
          change A (ψ b).1 (ψ a).1 = 1 ↔ _
          rw [h.symm (ψ b).1 (ψ a).1, hC.adj a b]
        by_cases hb : b = next8 a ∨ b = prev8 a
        · rw [if_pos hb, hbw.mpr hb, mul_one]
          rcases hbinT v (ψ b).1 with h0 | h0 <;> simp [h0]
        · rw [if_neg hb]
          rcases hbinT (ψ b).1 w with h0 | h1
          · rw [h0, mul_zero]
          · exact absurd (hbw.mp h1) hb
      rw [Finset.sum_congr rfl (fun b _ => hterm b)]
      have hnp : next8 a ≠ prev8 a := (show ∀ i, next8 i ≠ prev8 i by decide) a
      have hsp : (∑ b : Fin 8,
          if b = next8 a ∨ b = prev8 a then (if A v (ψ b).1 = 1 then (1 : ℤ) else 0) else 0) =
          (if A v (ψ (next8 a)).1 = 1 then (1 : ℤ) else 0) +
          (if A v (ψ (prev8 a)).1 = 1 then 1 else 0) := by
        have h1 : ∀ b : Fin 8,
            (if b = next8 a ∨ b = prev8 a then (if A v (ψ b).1 = 1 then (1 : ℤ) else 0) else 0) =
            (if b = next8 a then (if A v (ψ (next8 a)).1 = 1 then 1 else 0) else 0) +
            (if b = prev8 a then (if A v (ψ (prev8 a)).1 = 1 then 1 else 0) else 0) := by
          intro b
          by_cases h1 : b = next8 a <;> by_cases h2 : b = prev8 a
          · exact absurd (h1.symm.trans h2) hnp
          · simp [h1, hnp]
          · simp [h2, hnp.symm]
          · simp [h1, h2]
        rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_add_distrib]
        simp
      have hb : ∀ b : Fin 8, (if (M.getD i.val 0).testBit b.val then (1 : ℤ) else 0) = (if A v (ψ b).1 = 1 then 1 else 0) := by
        intro b; rw [hM i, testBit_mask8]; simp [v]
      rw [hsp, add_comm]; exact congrArg₂ (· + ·) (hb (prev8 a)).symm (hb (next8 a)).symm
    have hMbit : (M.getD i.val 0).testBit a.val = decide (A v w = 1) := by
      rw [hM i, testBit_mask8 A ψ _ a]
    rw [hMbit]
    by_cases hred : A v w = 1
    · have hrc := h.red_cap v w hred
      unfold common at hrc
      rw [hr0, zero_add] at hpart
      simp only [hred, decide_true, ↓reduceIte, hT_eq, hS_eq] at hpart ⊢
      linarith only [hrc, hpart]
    · have hblue : A v w = 0 := by rcases h.binary v w with h0 | h1; exact h0; exact absurd h1 hred
      have hbc := blue_pair_capacity h v w hvw_ne hblue
      have hdv9 := hu_deg v hvn
      have hdw9 := hu_deg w hwn
      unfold common at hbc
      rw [hr0, zero_add] at hpart
      simp only [hred, decide_false, Bool.false_eq_true, ↓reduceIte, hT_eq, hS_eq] at hpart ⊢
      linarith only [hbc, hpart, hdv9, hdw9]
  · intro i j hij
    change ((Finset.univ.filter (fun z : Fin 16 =>
        decide (A (β i).1 (β z).1 = 1) = true ∧
          decide (A (β j).1 (β z).1 = 1) = true)).card : ℤ) ≤
      (4 : ℤ) - 2 * (if decide (A (β i).1 (β j).1 = 1) then 1 else 0) -
        (bitCount 8 (M.getD i.val 0 &&& M.getD j.val 0) : ℤ)
    let v := (β i).1
    let w := (β j).1
    have hne : v ≠ w := fun he => hij (β.injective (Subtype.ext he))
    have hvn : v ≠ r := fun he => hroot.v_not_in_T (he ▸ (β i).2)
    have hwn : w ≠ r := fun he => hroot.v_not_in_T (he ▸ (β j).2)
    have hpart := sum_partition S T r hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
      (fun u => A v u * A u w)
    have hr0 : A v r * A r w = 0 := by
      rw [(h.symm v r).trans (hroot.blue_in_T v (β i).2), zero_mul]
    have hT_eq : (∑ u ∈ T, A v u * A u w) =
        ((Finset.univ.filter (fun z : Fin 16 =>
          decide (A v (β z).1 = 1) = true ∧ decide (A w (β z).1 = 1) = true)).card : ℤ) := by
      have hcard : (Finset.univ.filter (fun z : Fin 16 =>
          decide (A v (β z).1 = 1) = true ∧ decide (A w (β z).1 = 1) = true)).card =
          (T.filter (fun u => A v u = 1 ∧ A w u = 1)).card := by
        refine Finset.card_bij (fun z _ => (β z).1) ?_ ?_ ?_
        · intro z hz
          rw [Finset.mem_filter, decide_eq_true_eq, decide_eq_true_eq] at hz
          exact Finset.mem_filter.mpr ⟨(β z).2, hz.2.1, hz.2.2⟩
        · intro z₁ _ z₂ _ he; exact β.injective (Subtype.ext he)
        · intro u hu
          rw [Finset.mem_filter] at hu
          exact ⟨β.symm ⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu.2]⟩, by simp⟩
      rw [hcard, Finset.card_filter, Nat.cast_sum]

      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [h.symm u w]
      rcases hbinT v u with hx | hx <;> rcases hbinT w u with hy | hy <;> simp [hx, hy]
    have hS_eq : (∑ s ∈ S, A v s * A s w) = (bitCount 8 (M.getD i.val 0 &&& M.getD j.val 0) : ℤ) := by
      rw [← sum_equiv_finset S ψ (fun s => A v s * A s w), bitCount_eq_sum]
      push_cast
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Nat.testBit_and, hM i, hM j, testBit_mask8, testBit_mask8, h.symm (ψ a).1 w]
      dsimp [v, w]
      rcases hbinT (β i).1 (ψ a).1 with hx | hx <;> rcases hbinT (β j).1 (ψ a).1 with hy | hy <;> simp [hx, hy]
    by_cases hred : A v w = 1
    · have hrc := h.red_cap v w hred
      unfold common at hrc
      rw [hr0, zero_add] at hpart
      rw [hT_eq, hS_eq] at hpart; simp only [v,w] at hred; simp only [hred, decide_true, ↓reduceIte]
      linarith only [hpart, hrc]
    · have hblue : A v w = 0 := by rcases h.binary v w with h0 | h1; exact h0; exact absurd h1 hred
      have hbc := blue_pair_capacity h v w hne hblue
      have hdv9 := hu_deg v hvn
      have hdw9 := hu_deg w hwn
      unfold common at hbc
      rw [hr0, zero_add] at hpart
      rw [hT_eq, hS_eq] at hpart; simp only [v,w] at hred; simp only [hred, decide_false, Bool.false_eq_true, ↓reduceIte]
      linarith only [hpart, hbc, hdv9, hdw9]

theorem initState112_valid {A : Fin 25 → Fin 25 → ℤ} {T : Finset (Fin 25)}
    (h : Avoiding 2 9 A)
    (β : Fin 16 ≃ {z // z ∈ T}) (M : List ℕ) (_hMlen : M.length = 16)
    (hthree : ∀ j : Fin 16, bitCount 8 (M.getD j.val 0) = 3)
    (hR : Realized (cfg112 M) (fun _ => 9) (fun i j => decide (A (β i).1 (β j).1 = 1))) :
    StateValid (cfg112 M) (initState112 M) (fun _ => 9)
      (fun i j => decide (A (β i).1 (β j).1 = 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [initState112]
  · simp [initState112]
  · simp [initState112]
  · intro i
    have hD : (initState112 M).D.getD i.val 0 = 1 <<< 9 := by
      simp only [initState112, List.getD_eq_getElem?_getD, List.getElem?_replicate, i.isLt, ↓reduceIte, Option.getD_some]
    rw [hD, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp
  · intro i j hadj
    have hA : (initState112 M).A.getD i.val 0 =
        (List.range 16).foldl (fun acc j' =>
          if M.getD i.val 0 != M.getD j' 0 then acc ||| (1 <<< j') else acc) 0 := by
      simp [initState112, List.getD_eq_getElem?_getD, i.isLt]
    rw [hA, testBit_initA112_fold, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    refine ⟨j.isLt, fun hMeq => ?_⟩
    by_cases hij : i = j
    · subst hij; simp [h.loopless] at hadj
    · have hpair := hR.pair_cap i j hij
      change _ ≤ (4 : ℤ) - 2 * (if decide (A (β i).1 (β j).1 = 1) then 1 else 0) -
        (bitCount 8 (M.getD i.val 0 &&& M.getD j.val 0) : ℤ) at hpair
      have hge3 : 3 ≤ bitCount 8 (M.getD i.val 0 &&& M.getD j.val 0) := by
        rw [hMeq, Nat.and_self]
        exact le_of_eq (hthree j).symm

      simp only [hadj, ↓reduceIte] at hpair
      omega
  · intro i j hF
    have hFz : (initState112 M).F.getD i.val 0 = 0 := by
      simp only [initState112, List.getD_eq_getElem?_getD, List.getElem?_replicate, i.isLt, ↓reduceIte, Option.getD_some]
    rw [hFz, Nat.zero_testBit] at hF
    cases hF

/-- Compact fixed-degree-9 deduction + binary split tree for PR #13's `edge_hints.bin`. -/
inductive Cert112 where
  | leaf
  | killOne (i w : ℕ) (useCard : Bool)
  | pairElim (i j : ℕ) (e : Bool) (kind w : ℕ) (useCard : Bool) (next : Cert112)
  | branch (i j : ℕ) (blue red : Cert112)
  deriving Repr, DecidableEq

/-- Fast kernel checker for fixed degree 9 (`WeightedEdgeCover` without `d ∈ 0..10` loops). -/
def check112 (cfg : CapConfig 16 8) (st : State 16) : Cert112 → Bool
  | .leaf => false
  | .killOne i w useCard =>
      decide (i < 16) && oneBad cfg i 9 (st.A.getD i 0) (st.F.getD i 0) w useCard
  | .pairElim i j e kind w useCard next =>
      if decide (i < j) && decide (j < 16) && checkPairWitness cfg st i j 9 9 e kind w useCard then
        if possible st i j (!e) then
          check112 cfg (fixEdge st i j (!e)) next
        else true
      else false
  | .branch i j blue red =>
      if decide (i < j) && decide (j < 16) then
        check112 cfg (fixEdge st i j false) blue &&
        check112 cfg (fixEdge st i j true) red
      else false

theorem check112_sound (cfg : CapConfig 16 8) (st : State 16) (cert : Cert112)
    (hchk : check112 cfg st cert = true)
    {adj : Fin 16 → Fin 16 → Bool}
    (hR : Realized cfg (fun _ => 9) adj) (hV : StateValid cfg st (fun _ => 9) adj) : False := by
  induction cert generalizing st with
  | leaf =>
      simp [check112] at hchk
  | killOne i w useCard =>
      simp only [check112, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact oneBad_sound hR ⟨i, hchk.1⟩ (hV.adj_le_A ⟨i, hchk.1⟩) (hV.F_le_adj ⟨i, hchk.1⟩) hchk.2
  | pairElim i j e kind w useCard next ih =>
      unfold check112 at hchk
      by_cases hc : (decide (i < j) && decide (j < 16) &&
          checkPairWitness cfg st i j 9 9 e kind w useCard) = true
      · rw [if_pos hc] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hij, hj16⟩, hcw⟩ := hc
        let fi : Fin 16 := ⟨i, lt_trans hij hj16⟩
        let fj : Fin 16 := ⟨j, hj16⟩
        have hne : fi ≠ fj := fun he => Nat.ne_of_lt hij (congrArg Fin.val he)
        have hnot_e : adj fi fj ≠ e := by
          intro he
          rw [← he] at hcw
          exact checkPairWitness_sound hR hV hne hcw
        have heq_not : adj fi fj = !e := by
          cases hadj : adj fi fj <;> cases e <;> simp_all
        by_cases hposs : possible st i j (!e) = true
        · rw [if_pos hposs] at hchk
          exact ih _ hchk (fixEdge_valid hR hV hne heq_not)
        · have hp := possible_of_valid hV fi fj
          rw [heq_not] at hp
          exact absurd hp hposs
      · rw [if_neg hc] at hchk
        cases hchk
  | branch i j blue red ihb ihr =>
      unfold check112 at hchk
      by_cases hij : (decide (i < j) && decide (j < 16)) = true
      · rw [if_pos hij, Bool.and_eq_true] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hij
        let fi : Fin 16 := ⟨i, lt_trans hij.1 hij.2⟩
        let fj : Fin 16 := ⟨j, hij.2⟩
        have hne : fi ≠ fj := fun he => Nat.ne_of_lt hij.1 (congrArg Fin.val he)
        cases hadj : adj fi fj
        · exact ihb _ hchk.1 (fixEdge_valid hR hV hne hadj)
        · exact ihr _ hchk.2 (fixEdge_valid hR hV hne hadj)
      · rw [if_neg hij] at hchk
        cases hchk

#print axioms check112_sound
end LeapsInBounds.Proofs.BookRamseyOneLow112
