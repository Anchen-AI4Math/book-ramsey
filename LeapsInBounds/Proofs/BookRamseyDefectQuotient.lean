module

public import LeapsInBounds.Proofs.BookRamseyDefectCommutator

public import LeapsInBounds.Proofs.BookRamseyLowMask112
@[expose] public section

/-! # Graph realization and deficit identities for 110 and 111 edges -/

namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient

open scoped BigOperators
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

/-! ## GMP-friendly bitmask helpers on `0..24` -/

def bitCountN (n x : ℕ) : ℕ :=
  (List.range n).countP (fun i => x.testBit i)

theorem bitCountN_eq_sum (n x : ℕ) :
    bitCountN n x = ∑ i : Fin n, if x.testBit i.val then 1 else 0 := by
  unfold bitCountN
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hcard : ((List.range n).filter (fun i => x.testBit i)).toFinset.card =
      (Finset.univ.filter (fun i : Fin n => x.testBit i.val)).card := by
    refine Finset.card_bij (fun i hi => ⟨i, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1⟩) ?_ ?_ ?_
    · intro i hi
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
      simp [hi.2]
    · intro a₁ _ a₂ _ he
      exact congrArg Fin.val he
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i.val, ?_, rfl⟩
      simp [List.mem_toFinset, List.mem_range, i.isLt, hi]
  rw [hcard, Finset.card_filter]

def natListLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else natListLe as bs

def bitmaskToFinset (n mask : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => mask.testBit v.val

@[simp] theorem mem_bitmaskToFinset {n mask : ℕ} {v : Fin n} :
    v ∈ bitmaskToFinset n mask ↔ mask.testBit v.val = true := by
  simp [bitmaskToFinset]

theorem card_bitmaskToFinset (n mask : ℕ) :
    (bitmaskToFinset n mask).card = bitCountN n mask := by
  unfold bitmaskToFinset
  rw [bitCountN_eq_sum, Finset.card_filter]


theorem card_inter_bounds {α : Type*} [DecidableEq α] (U X Y : Finset α)
    (hX : X ⊆ U) (hY : Y ⊆ U) :
    X.card + Y.card ≤ U.card + (X ∩ Y).card ∧ (X ∩ Y).card ≤ min X.card Y.card := by
  have h1 : (X ∪ Y).card + (X ∩ Y).card = X.card + Y.card := Finset.card_union_add_card_inter X Y
  have h2 : (X ∪ Y).card ≤ U.card := Finset.card_le_card (Finset.union_subset hX hY)
  have h3 : (X ∩ Y).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
  have h4 : (X ∩ Y).card ≤ Y.card := Finset.card_le_card Finset.inter_subset_right
  omega

/-! ## Quotient model, realized graph invariant, and partition structures -/

structure QModel where
  m : ℕ
  g : ℕ
  K : List ℕ
  M : List ℕ
  deriving Repr, DecidableEq

def QModel.n (qm : QModel) : ℕ := 25 - qm.m

def QModel.qEntry (qm : QModel) (i j : ℕ) : ℕ :=
  if i == j then 0
  else
    let ki := qm.K.getD i 0
    let kj := qm.K.getD j 0
    let pairInH := qm.M.countP fun a => a.testBit i && a.testBit j
    2 - bitCountN qm.m (ki &&& kj) - pairInH

def QModel.rem (qm : QModel) (i : ℕ) : ℕ :=
  let ki := qm.K.getD i 0
  let gi := 1 + 2 * bitCountN qm.m ki - qm.m
  let qSum := ((List.range qm.m).map fun j => qm.qEntry i j).sum
  gi - qSum

def QModel.hiCap (qm : QModel) (mv i : ℕ) : ℕ :=
  let ki := qm.K.getD i 0
  3 - (if mv.testBit i then 1 else 0) - bitCountN qm.m (ki &&& mv)

def QModel.loCap (qm : QModel) (mv i : ℕ) : ℕ :=
  qm.hiCap mv i - qm.rem i

structure QPart where
  cells : List ℕ
  allow : List ℕ
  req : List ℕ
  deriving Repr, DecidableEq

def cellRelIdx (_qm : QModel) (p : QPart) (v : ℕ) : ℕ :=
  p.cells.findIdx fun C => C.testBit v

/-! ## Realized Graph Bridge -/

structure RealizedQuot (qm : QModel) (A : Fin 25 → Fin 25 → ℤ)
    (α : Fin qm.m ≃ {u // u ∈ lowVertices A})
    (β : Fin qm.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) : Prop where
  hm_bounds : qm.m = 3 ∨ qm.m = 5
  hKlen : qm.K.length = qm.m
  hMlen : qm.M.length = qm.n
  hA : Avoiding 2 9 A
  hdeg : ∀ u, deg A u = 8 ∨ deg A u = 9
  hK_spec : ∀ i j : Fin qm.m, A (α i).1 (α j).1 = if (qm.K.getD i.val 0).testBit j.val then 1 else 0
  hM_spec : ∀ i : Fin qm.m, ∀ v : Fin qm.n, A (α i).1 (β v).1 = if (qm.M.getD v.val 0).testBit i.val then 1 else 0

theorem low_high_disjoint_cover (A : Fin 25 → Fin 25 → ℤ) :
    Disjoint (lowVertices A) (Finset.univ \ lowVertices A) ∧
    lowVertices A ∪ (Finset.univ \ lowVertices A) = Finset.univ := by
  refine ⟨disjoint_sdiff_self_right, ?_⟩
  ext x; simp [or_comm]

theorem sum_over_L {A : Fin 25 → Fin 25 → ℤ} {m : ℕ}
    (α : Fin m ≃ {u // u ∈ lowVertices A}) (f : Fin 25 → ℤ) :
    (∑ u ∈ lowVertices A, f u) = ∑ i : Fin m, f (α i).1 := by
  symm
  exact Finset.sum_bij (fun i _ => (α i).1) (fun i _ => (α i).2)
    (fun i₁ _ i₂ _ he => α.injective (Subtype.ext he))
    (fun u hu => ⟨α.symm ⟨u, hu⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ => rfl)

theorem sum_over_H {A : Fin 25 → Fin 25 → ℤ} {n : ℕ}
    (β : Fin n ≃ {u // u ∈ Finset.univ \ lowVertices A}) (f : Fin 25 → ℤ) :
    (∑ u ∈ Finset.univ \ lowVertices A, f u) = ∑ v : Fin n, f (β v).1 := by
  symm
  exact Finset.sum_bij (fun v _ => (β v).1) (fun v _ => (β v).2)
    (fun v₁ _ v₂ _ he => β.injective (Subtype.ext he))
    (fun u hu => ⟨β.symm ⟨u, hu⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ => rfl)

theorem low_deg_eq_8 {A : Fin 25 → Fin 25 → ℤ} {m : ℕ}
    (α : Fin m ≃ {u // u ∈ lowVertices A}) (i : Fin m) : deg A (α i).1 = 8 :=
  (Finset.mem_filter.mp (α i).2).2

theorem high_deg_eq_9 {A : Fin 25 → Fin 25 → ℤ} {n : ℕ}
    (hdeg : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (β : Fin n ≃ {u // u ∈ Finset.univ \ lowVertices A}) (v : Fin n) : deg A (β v).1 = 9 := by
  have hnv : (β v).1 ∉ lowVertices A := (Finset.mem_sdiff.mp (β v).2).2
  rcases hdeg (β v).1 with h8 | h9
  · exfalso; apply hnv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h8⟩
  · exact h9

theorem card_L_eq {A : Fin 25 → Fin 25 → ℤ} {m : ℕ}
    (α : Fin m ≃ {u // u ∈ lowVertices A}) : (lowVertices A).card = m := by
  have h1 := Fintype.card_congr α
  simpa using h1.symm

theorem qEntry_eq_deficit {qm : QModel} {A : Fin 25 → Fin 25 → ℤ}
    {α : Fin qm.m ≃ {u // u ∈ lowVertices A}}
    {β : Fin qm.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}
    (hR : RealizedQuot qm A α β) (i j : Fin qm.m) :
    (qm.qEntry i.val j.val : ℤ) = deficit 2 9 A (α i).1 (α j).1 := by
  have hd_nonneg := deficit_nonnegative hR.hA (α i).1 (α j).1
  unfold QModel.qEntry
  by_cases hij : i = j
  · subst hij
    simp [deficit_diag hR.hA (α i).1]
  · have hijv : i.val ≠ j.val := fun he => hij (Fin.ext he)
    have hbne : (i.val == j.val) = false := beq_false_of_ne hijv
    simp only [hbne, Bool.false_eq_true, ↓reduceIte]
    have hdisj := (low_high_disjoint_cover A).1
    have hcov := (low_high_disjoint_cover A).2
    have hneA : (α i).1 ≠ (α j).1 := fun he => hij (α.injective (Subtype.ext he))
    have hdef := low_pair_deficit_formula hR.hA hdisj hcov hneA (low_deg_eq_8 α i) (low_deg_eq_8 α j)
    have hsumL : (∑ k ∈ lowVertices A, A (α i).1 k * A (α j).1 k) =
        (bitCountN qm.m (qm.K.getD i.val 0 &&& qm.K.getD j.val 0) : ℤ) := by
      rw [sum_over_L α, bitCountN_eq_sum]
      push_cast
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hR.hK_spec i k, hR.hK_spec j k]
      simp only [Nat.testBit_and]
      cases (qm.K.getD i.val 0).testBit k.val <;> cases (qm.K.getD j.val 0).testBit k.val <;> simp
    have hsumH : (∑ w ∈ Finset.univ \ lowVertices A, A (α i).1 w * A (α j).1 w) =
        ((qm.M.countP fun a => a.testBit i.val && a.testBit j.val : ℕ) : ℤ) := by
      rw [sum_over_H β]
      have hcnt : qm.M.countP (fun a => a.testBit i.val && a.testBit j.val) =
          ∑ v : Fin qm.n, if (qm.M.getD v.val 0).testBit i.val && (qm.M.getD v.val 0).testBit j.val then 1 else 0 := by
        rw [List.countP_eq_length_filter]
        have hmap : qm.M = (List.finRange qm.n).map (fun v : Fin qm.n => qm.M.getD v.val 0) := by
          apply List.ext_getElem
          · simp [hR.hMlen]
          · intro idx hi1 hi2
            simp [List.getD_eq_getElem?_getD, hi1]
        conv_lhs => rw [hmap]
        rw [List.filter_map, List.length_map]
        simp only [Function.comp_def]
        have hlen_eq : ((List.finRange qm.n).filter (fun v : Fin qm.n =>
            (qm.M.getD v.val 0).testBit i.val && (qm.M.getD v.val 0).testBit j.val)).length =
            (Finset.univ.filter (fun v : Fin qm.n =>
              (qm.M.getD v.val 0).testBit i.val && (qm.M.getD v.val 0).testBit j.val)).card := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange qm.n).filter _)]
          congr 1; ext v; simp
        rw [hlen_eq, Finset.card_filter]
      rw [hcnt]
      push_cast
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [hR.hM_spec i v, hR.hM_spec j v]
      cases (qm.M.getD v.val 0).testBit i.val <;> cases (qm.M.getD v.val 0).testBit j.val <;> simp
    rw [hsumL, hsumH] at hdef
    omega

theorem k_deg_eq {qm : QModel} {A : Fin 25 → Fin 25 → ℤ}
    {α : Fin qm.m ≃ {u // u ∈ lowVertices A}}
    {β : Fin qm.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}
    (hR : RealizedQuot qm A α β) (i : Fin qm.m) :
    (∑ j ∈ lowVertices A, A (α i).1 j) = (bitCountN qm.m (qm.K.getD i.val 0) : ℤ) := by
  rw [sum_over_L α, bitCountN_eq_sum]
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hR.hK_spec i j]


theorem rem_eq_mix_sum {qm : QModel} {A : Fin 25 → Fin 25 → ℤ}
    {α : Fin qm.m ≃ {u // u ∈ lowVertices A}}
    {β : Fin qm.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}
    (hR : RealizedQuot qm A α β) (i : Fin qm.m) :
    (qm.rem i.val : ℤ) = ∑ v : Fin qm.n, deficit 2 9 A (α i).1 (β v).1 := by
  have hdisj := (low_high_disjoint_cover A).1
  have hcov := (low_high_disjoint_cover A).2
  have hrem := low_rem_mix_sum hR.hA hR.hdeg hdisj hcov rfl (α i).2
  rw [sum_over_H β] at hrem
  have hnonneg : 0 ≤ ∑ v : Fin qm.n, deficit 2 9 A (α i).1 (β v).1 :=
    Finset.sum_nonneg (fun v _ => deficit_nonnegative hR.hA _ _)
  have hLcard := card_L_eq α
  have hki := k_deg_eq hR i
  have hqsum : (∑ j ∈ lowVertices A, deficit 2 9 A (α i).1 j) =
      (((List.range qm.m).map fun j => qm.qEntry i.val j).sum : ℤ) := by
    rw [sum_over_L α]
    have hmap : ((List.range qm.m).map fun j => qm.qEntry i.val j) =
        (List.finRange qm.m).map (fun j : Fin qm.m => qm.qEntry i.val j.val) := by
      apply List.ext_getElem <;> simp
    have he : (List.finRange qm.m).toFinset = Finset.univ := by ext j; simp
    rw [hmap, ← he, List.sum_toFinset _ (List.nodup_finRange qm.m)]
    rw [Nat.cast_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun j _ => (qEntry_eq_deficit hR i j).symm))
  rw [hLcard, hki, hqsum] at hrem
  simp only [QModel.rem]
  omega

theorem mv_deg_eq {qm : QModel} {A : Fin 25 → Fin 25 → ℤ}
    {α : Fin qm.m ≃ {u // u ∈ lowVertices A}}
    {β : Fin qm.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}
    (hR : RealizedQuot qm A α β) (v : Fin qm.n) :
    (∑ i ∈ lowVertices A, A (β v).1 i) = (bitCountN qm.m (qm.M.getD v.val 0) : ℤ) := by
  rw [sum_over_L α, bitCountN_eq_sum]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hR.hA.symm (β v).1 (α i).1, hR.hM_spec i v]


theorem mix_eq_hiCap_sub {qm : QModel} {A : Fin 25 → Fin 25 → ℤ}
    {α : Fin qm.m ≃ {u // u ∈ lowVertices A}}
    {β : Fin qm.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}
    (hR : RealizedQuot qm A α β) (i : Fin qm.m) (v : Fin qm.n) :
    deficit 2 9 A (α i).1 (β v).1 =
      (qm.hiCap (qm.M.getD v.val 0) i.val : ℤ) -
        ∑ w : Fin qm.n, if (qm.M.getD w.val 0).testBit i.val then A (β v).1 (β w).1 else 0 := by
  have hdisj := (low_high_disjoint_cover A).1
  have hcov := (low_high_disjoint_cover A).2
  have hmf := mix_deficit_formula hR.hA hR.hdeg hdisj hcov (α i).2 (β v).2
    (low_deg_eq_8 α i) (high_deg_eq_9 hR.hdeg β v)
  have hsumL : (∑ j ∈ lowVertices A, A (α i).1 j * A (β v).1 j) =
      (bitCountN qm.m (qm.K.getD i.val 0 &&& qm.M.getD v.val 0) : ℤ) := by
    rw [sum_over_L α, bitCountN_eq_sum]
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hR.hK_spec i j, hR.hA.symm (β v).1 (α j).1, hR.hM_spec j v]
    simp only [Nat.testBit_and]
    cases (qm.K.getD i.val 0).testBit j.val <;> cases (qm.M.getD v.val 0).testBit j.val <;> simp
  have hsumH : (∑ w ∈ Finset.univ \ lowVertices A, A (β v).1 w * A (α i).1 w) =
      ∑ w : Fin qm.n, if (qm.M.getD w.val 0).testBit i.val then A (β v).1 (β w).1 else 0 := by
    rw [sum_over_H β]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [hR.hM_spec i w]
    cases (qm.M.getD w.val 0).testBit i.val <;> simp
  rw [hR.hM_spec i v, hsumL, hsumH] at hmf
  have hnonneg : (bitCountN qm.m (qm.K.getD i.val 0 &&& qm.M.getD v.val 0) : ℤ) ≤
      (3 : ℤ) - (if (qm.M.getD v.val 0).testBit i.val then 1 else 0) := by
    have h0 := deficit_nonnegative hR.hA (α i).1 (β v).1
    have hsumH_ge : 0 ≤ ∑ w : Fin qm.n, if (qm.M.getD w.val 0).testBit i.val then A (β v).1 (β w).1 else 0 := by
      refine Finset.sum_nonneg (fun w _ => ?_)
      split_ifs with hb
      · rcases hR.hA.binary (β v).1 (β w).1 with h | h <;> omega
      · omega
    omega
  have hcast : (qm.hiCap (qm.M.getD v.val 0) i.val : ℤ) =
      (3 : ℤ) - (if (qm.M.getD v.val 0).testBit i.val then 1 else 0) -
        (bitCountN qm.m (qm.K.getD i.val 0 &&& qm.M.getD v.val 0) : ℤ) := by
    simp only [QModel.hiCap]
    split_ifs at * <;> omega

  rw [hcast]
  omega

def lowMask {A : Fin 25 → Fin 25 → ℤ} {m : ℕ}
    (α : Fin m ≃ {u // u ∈ lowVertices A}) (u : Fin 25) : ℕ :=
  ∑ j ∈ Finset.range m, if (if h : j < m then decide (A (α ⟨j,h⟩).1 u = 1) else false)
    then 2 ^ j else 0

theorem lowMask_spec {A : Fin 25 → Fin 25 → ℤ} {m : ℕ}
    (h : Avoiding 2 9 A) (α : Fin m ≃ {u // u ∈ lowVertices A}) (u : Fin 25) (i : Fin m) :
    A (α i).1 u = if (lowMask α u).testBit i.val then 1 else 0 := by
  unfold lowMask
  rw [BookRamseyOneLow112.testBit_sum_pow2_8
    (fun j => if hj : j < m then decide (A (α ⟨j,hj⟩).1 u = 1) else false) m i.val]
  rcases h.binary (α i).1 u with ha | ha <;> simp [i.isLt, ha]

theorem exists_realizedQuot {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 110 ∨ redEdgeCount A = 111) :
    ∃ (qm : QModel) (α : Fin qm.m ≃ {u // u ∈ lowVertices A})
      (β : Fin qm.n ≃ {u // u ∈ Finset.univ \ lowVertices A}), RealizedQuot qm A α β := by
  let m := (lowVertices A).card
  let α := (Fintype.equivFinOfCardEq (show Fintype.card {u // u ∈ lowVertices A} = m by simp [m])).symm
  have hc : Fintype.card ↥(Finset.univ \ lowVertices A) = 25 - m := by
    simp [m]
  let β := (Fintype.equivFinOfCardEq hc).symm
  let qm : QModel := ⟨m, 0, List.ofFn (fun i => lowMask α (α i).1),
    List.ofFn (fun v => lowMask α (β v).1)⟩
  refine ⟨qm, α, β, ?_, ?_, ?_, h, degrees, ?_, ?_⟩
  · exact edges.elim (fun e => Or.inr (low_count_110 h degrees e))
      (fun e => Or.inl (low_count_111 h degrees e))
  · simp [qm]
  · simp [qm, QModel.n]
  · intro i j
    rw [h.symm]
    simpa [qm, List.getD_eq_getElem?_getD, i.isLt] using lowMask_spec h α (α i).1 j
  · intro i v
    simp only [qm, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (show v.val < 25 - m from v.isLt), Option.getD_some]
    exact lowMask_spec h α (β v).1 i


theorem mixed_count_bounds {qm : QModel} {A : Fin 25 → Fin 25 → ℤ}
    {α : Fin qm.m ≃ {u // u ∈ lowVertices A}}
    {β : Fin qm.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}
    (hR : RealizedQuot qm A α β) (i : Fin qm.m) (v : Fin qm.n) :
    let mv := qm.M.getD v.val 0
    let count := ∑ w : Fin qm.n, if (qm.M.getD w.val 0).testBit i.val then A (β v).1 (β w).1 else 0
    (qm.loCap mv i.val : ℤ) ≤ count ∧ count ≤ (qm.hiCap mv i.val : ℤ) := by
  have hd := mix_eq_hiCap_sub hR i v
  have hp := deficit_nonnegative hR.hA (α i).1 (β v).1
  have hr : deficit 2 9 A (α i).1 (β v).1 ≤ (qm.rem i.val : ℤ) := by
    rw [rem_eq_mix_sum hR i]
    exact Finset.single_le_sum (f := fun w => deficit 2 9 A (α i).1 (β w).1)
      (fun w _ => deficit_nonnegative hR.hA _ _) (Finset.mem_univ v)
  have hc : 0 ≤ ∑ w : Fin qm.n, if (qm.M.getD w.val 0).testBit i.val then A (β v).1 (β w).1 else 0 := by
    refine Finset.sum_nonneg fun w _ => ?_
    rcases hR.hA.binary (β v).1 (β w).1 with hw | hw <;> simp [hw]
    split <;> omega
  simp only [QModel.loCap]
  omega

end LeapsInBounds.Proofs.BookRamseyDefectQuotient

