module

public import LeapsInBounds.Proofs.BookRamseyDefectDomains

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

/-! Cellwise endpoint removal. The two Kronecker terms subtract adjacency
only from the opposite endpoint's row. Their sum subtracts both slots from
the available room, even when both endpoints belong to the same cell. -/

private theorem erase_pair_sum {n : ℕ} (C : Finset (Fin n)) (v w : Fin n) (hne : v ≠ w)
    (f : Fin n → ℤ) :
    (∑ z ∈ (C.erase v).erase w, f z) = (∑ z ∈ C, f z) -
      (if v ∈ C then f v else 0) - (if w ∈ C then f w else 0) := by
  have step (S : Finset (Fin n)) (i : Fin n) :
      (∑ z ∈ S.erase i, f z) = (∑ z ∈ S, f z) - (if i ∈ S then f i else 0) := by
    by_cases hi : i ∈ S
    · rw [Finset.sum_erase_eq_sub hi, if_pos hi]
    · rw [Finset.erase_eq_of_notMem hi, if_neg hi, sub_zero]
  rw [step, step C]
  simp [Ne.symm hne]

theorem cell_inter_bounds {n : ℕ} (C : Finset (Fin n)) (v w : Fin n) (hne : v ≠ w)
    (f g : Fin n → ℤ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hg : ∀ i, g i = 0 ∨ g i = 1)
    (hv : f v = 0) (hw : g w = 0) (he : g v = f w) :
    let x := (∑ z ∈ C, f z) - if w ∈ C then f w else 0
    let y := (∑ z ∈ C, g z) - if v ∈ C then f w else 0
    let s := (C.card : ℤ) - (if v ∈ C then 1 else 0) - (if w ∈ C then 1 else 0)
    let c := ∑ z ∈ C, f z * g z
    max 0 (x+y-s) ≤ c ∧ c ≤ min x y := by
  let U := (C.erase v).erase w
  have aux :
      max 0 ((∑ z ∈ U, f z) + (∑ z ∈ U, g z) - ∑ _z ∈ U, (1 : ℤ)) ≤
        (∑ z ∈ U, f z * g z) ∧
      (∑ z ∈ U, f z * g z) ≤ min (∑ z ∈ U, f z) (∑ z ∈ U, g z) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine ⟨max_le (Finset.sum_nonneg ?_) (Finset.sum_le_sum ?_),
      le_min (Finset.sum_le_sum ?_) (Finset.sum_le_sum ?_)⟩
    all_goals
      intro i _
      rcases hf i with h|h <;> rcases hg i with k|k <;> simp [h,k]
  simpa only [U, erase_pair_sum C v w hne, hv, hw, he, zero_mul, mul_zero, ite_self,
    sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one] using aux

def cellHit (cells : List ℕ) (j : Fin cells.length) (u : ℕ) :=
  (cells.getD j.val 0).testBit u

def shortened (cells : List ℕ) (j : Fin cells.length) (r : List ℕ) (u : ℕ) (e : ℤ) : ℤ :=
  (r.getD j.val 0 : ℤ) - if cellHit cells j u then e else 0

def room (n : ℕ) (cells : List ℕ) (j : Fin cells.length) (v w : ℕ) : ℤ :=
  (bitCountN n (cells.getD j.val 0) : ℤ) -
    (if cellHit cells j v then 1 else 0) - (if cellHit cells j w then 1 else 0)

def pairLower (n : ℕ) (cells : List ℕ) (r s : List ℕ) (v w : ℕ) (e : ℤ) : ℤ :=
  ∑ j : Fin cells.length, max 0
    (shortened cells j r w e + shortened cells j s v e - room n cells j v w)

def pairUpper (cells : List ℕ) (r s : List ℕ) (v w : ℕ) (e : ℤ) : ℤ :=
  ∑ j : Fin cells.length, min (shortened cells j r w e) (shortened cells j s v e)

variable {q : QModel} {A : Fin 25 → Fin 25 → ℤ}
  {α : Fin q.m ≃ {u // u ∈ lowVertices A}}
  {β : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}} {cells : List ℕ}

theorem partition_sum (hp : cellsPartition q.n cells) (f : Fin q.n → ℤ) :
    (∑ j : Fin cells.length, ∑ z ∈ bitmaskToFinset q.n (cells.getD j.val 0), f z) =
    ∑ z, f z := by
  simp_rw [bitmaskToFinset, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨j,hj,hu⟩ := hp.2.2 z
  rw [Finset.sum_eq_single j]
  · rw [if_pos hj]
  · intro k _ hne
    exact if_neg (fun h => hne (hu k h))
  · simp

theorem highCounts_eq_sum (hr : RealizedQuot q A α β) (cells : List ℕ)
    (v : Fin q.n) (j : Fin cells.length) :
    ((highCounts (qm := q) β cells v).getD j.val 0 : ℤ) =
      ∑ z ∈ bitmaskToFinset q.n (cells.getD j.val 0), A (β v).1 (β z).1 := by
  rw [BookRamseyOneLow112.sum_filter_one_eq_card _ _ (fun z _ => hr.hA.binary _ _)]
  simp [bitmaskToFinset, highCounts, rowCountVec, List.getD_eq_getElem?_getD,
    j.isLt, Finset.filter_filter]

theorem counts_pair_interval (hr : RealizedQuot q A α β) (hp : cellsPartition q.n cells)
    (v w : Fin q.n) (hne : v ≠ w) :
    let r := highCounts (qm := q) β cells v
    let s := highCounts (qm := q) β cells w
    let e := A (β v).1 (β w).1
    let N := ∑ z : Fin q.n, A (β v).1 (β z).1 * A (β w).1 (β z).1
    pairLower q.n cells r s v.val w.val e ≤ N ∧
    N ≤ pairUpper cells r s v.val w.val e := by
  dsimp only
  rw [← partition_sum (q := q) hp]
  have aux (j : Fin cells.length) := cell_inter_bounds
    (bitmaskToFinset q.n (cells.getD j.val 0)) v w hne
    (fun z => A (β v).1 (β z).1) (fun z => A (β w).1 (β z).1)
    (fun z => hr.hA.binary _ _) (fun z => hr.hA.binary _ _)
    (hr.hA.loopless _) (hr.hA.loopless _) (hr.hA.symm _ _)
  simp only [mem_bitmaskToFinset, card_bitmaskToFinset] at aux
  unfold pairLower pairUpper shortened room cellHit
  simp_rw [highCounts_eq_sum hr]
  exact ⟨Finset.sum_le_sum fun j _ => (aux j).1, Finset.sum_le_sum fun j _ => (aux j).2⟩

def QModel.pairCap (q : QModel) (v w : Fin q.n) (e : ℤ) :=
  4 - 2 * e - bitCountN q.m (q.M.getD v.val 0 &&& q.M.getD w.val 0)

theorem counts_deficit_interval (hr : RealizedQuot q A α β) (hp : cellsPartition q.n cells)
    (v w : Fin q.n) (hne : v ≠ w) :
    let r := highCounts (qm := q) β cells v
    let s := highCounts (qm := q) β cells w
    let e := A (β v).1 (β w).1
    let cap := q.pairCap v w e
    let D := deficit 2 9 A (β v).1 (β w).1
    max 0 (cap - pairUpper cells r s v.val w.val e) ≤ D ∧
      D ≤ cap - pairLower q.n cells r s v.val w.val e := by
  obtain ⟨hd,hc⟩ := low_high_disjoint_cover A
  have hl : (∑ i ∈ lowVertices A, A i (β v).1 * A i (β w).1) =
      (bitCountN q.m (q.M.getD v.val 0 &&& q.M.getD w.val 0) : ℤ) := by
    rw [sum_over_L α, bitCountN_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr.hM_spec i v, hr.hM_spec i w, Nat.testBit_and]
    cases (q.M.getD v.val 0).testBit i.val <;>
      cases (q.M.getD w.val 0).testBit i.val <;> simp
  have H := high_pair_deficit_formula hr.hA hd hc
    (fun he => hne (β.injective (Subtype.ext he))) (high_deg_eq_9 hr.hdeg β v)
    (high_deg_eq_9 hr.hdeg β w)
  rw [hl, sum_over_H β] at H
  have hs := counts_pair_interval hr hp v w hne
  have hn := deficit_nonnegative hr.hA (β v).1 (β w).1
  dsimp only [QModel.pairCap] at hs ⊢
  omega

end LeapsInBounds.Proofs.BookRamseyDefectQuotient

