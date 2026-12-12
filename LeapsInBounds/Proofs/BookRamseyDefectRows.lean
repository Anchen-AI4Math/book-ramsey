module

public import LeapsInBounds.Proofs.BookRamseyDefectQuotient

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient

open scoped BigOperators
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

/-! ## Cell Partition, State Validity, Count Vectors, and Domains -/

def rowCountVec (n : ℕ) (cells : List ℕ) (R : Fin n → Fin n → Bool) (v : Fin n) : List ℕ :=
  cells.map fun C => (Finset.univ.filter fun w : Fin n => C.testBit w.val && R v w).card

def cellsPartition (n : ℕ) (cells : List ℕ) : Prop :=
  cells ≠ [] ∧
  (∀ c ∈ cells, c ≠ 0 ∧ c < 2 ^ n) ∧
  (∀ v : Fin n, ∃! c : Fin cells.length, (cells.getD c.val 0).testBit v.val = true)

variable {qm : QModel} {A : Fin 25 → Fin 25 → ℤ}
    {α : Fin qm.m ≃ {u // u ∈ lowVertices A}}
    {β : Fin qm.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}
    {cells : List ℕ}

def highCounts (β : Fin qm.n ≃ {u // u ∈ Finset.univ \ lowVertices A})
    (cells : List ℕ) (v : Fin qm.n) : List ℕ :=
  rowCountVec qm.n cells (fun x y => decide (A (β x).1 (β y).1 = 1)) v

theorem counts_sum (hR : RealizedQuot qm A α β)
    (hp : cellsPartition qm.n cells) (v : Fin qm.n)
    (P : Fin qm.n → Bool) (Q : Fin cells.length → Bool)
    (hu : ∀ c w, (cells.getD (Fin.val c) 0).testBit (Fin.val w) = true → Q c = P w) :
    (∑ c : Fin cells.length, if Q c then ((highCounts (qm := qm) β cells v).getD c.val 0 : ℤ) else 0) =
    ∑ w : Fin qm.n, if P w then A (β v).1 (β w).1 else 0 := by
  let f := fun w : Fin qm.n => A (β v).1 (β w).1
  let hit := fun (c : Fin cells.length) (w : Fin qm.n) => (cells.getD c.val 0).testBit w.val
  have he (c : Fin cells.length) :
      ((highCounts (qm := qm) β cells v).getD c.val 0 : ℤ) =
      ∑ w : Fin qm.n, if hit c w then f w else 0 := by
    rw [← Finset.sum_filter, BookRamseyOneLow112.sum_filter_one_eq_card _ f
      (fun w _ => hR.hA.binary _ _)]
    simp [highCounts, rowCountVec, List.getD_eq_getElem?_getD, c.isLt, hit, f, Finset.filter_filter]
  simp_rw [he, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨c, hc, huniq⟩ := hp.2.2 w
  rw [Finset.sum_eq_single c]
  · simp only [hit, hc, hu c w hc, f, ↓reduceIte]
  · intro b _ hne
    have hb : ¬ hit b w = true := fun h => hne (huniq b h)
    simp [hb]
  · simp

theorem counts_degree (hR : RealizedQuot qm A α β)
    (hp : cellsPartition qm.n cells) (v : Fin qm.n) :
    (∑ c : Fin cells.length, ((highCounts (qm := qm) β cells v).getD c.val 0 : ℤ)) =
      9 - (bitCountN qm.m (qm.M.getD v.val 0) : ℤ) := by
  have hd := high_deg_eq_9 hR.hdeg β v
  obtain ⟨hdj, hcov⟩ := low_high_disjoint_cover A
  unfold deg at hd
  have hu := Finset.sum_union hdj (f := A (β v).1)
  rw [hcov] at hu
  rw [hu, mv_deg_eq hR v, sum_over_H β] at hd
  have hs := counts_sum hR hp v (fun _ => true) (fun _ => true) (fun _ _ _ => rfl)
  simp only [↓reduceIte] at hs
  omega

theorem counts_mixed_bounds (hR : RealizedQuot qm A α β)
    (hp : cellsPartition qm.n cells) (v : Fin qm.n) (i : Fin qm.m)
    (labels : Fin cells.length → ℕ)
    (hu : ∀ (c : Fin cells.length) (w : Fin qm.n),
      (cells.getD c.val 0).testBit w.val = true → labels c = qm.M.getD w.val 0) :
    let mv := qm.M.getD v.val 0
    let N := ∑ c : Fin cells.length, if (labels c).testBit i.val then
      ((highCounts (qm := qm) β cells v).getD c.val 0 : ℤ) else 0
    (qm.loCap mv i.val : ℤ) ≤ N ∧ N ≤ (qm.hiCap mv i.val : ℤ) := by
  have he := counts_sum hR hp v (fun w => (qm.M.getD w.val 0).testBit i.val)
    (fun c => (labels c).testBit i.val) (fun c w h => by rw [hu c w h])
  dsimp only
  rw [he]
  exact mixed_count_bounds hR i v

end LeapsInBounds.Proofs.BookRamseyDefectQuotient


