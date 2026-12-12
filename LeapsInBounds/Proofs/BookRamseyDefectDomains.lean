module

public import LeapsInBounds.Proofs.BookRamseyDefectCells
public import LeapsInBounds.Proofs.OneLow112.Deficits

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted

/-! A cell has constant low-attachment mask. From a source of mask m, every target
in a cell is available except the source itself, unless more than two common low
neighbours already rule out every red edge. Use the shared bounded-composition
enumerator and filter mixed constraints at the leaves. -/

def rootMax (qm : QModel) (m : ℕ) (c : Fin (rootCells qm).length) : ℕ :=
  if bitCountN qm.m (m &&& rootLabel qm c) ≤ 2 then
    bitCountN qm.n ((rootCells qm).getD c.val 0) - (if rootLabel qm c = m then 1 else 0)
  else 0

def rootMixed (qm : QModel) (m : ℕ) (r : List ℕ) : Bool :=
  (List.finRange qm.m).all fun i =>
    let N := ∑ c : Fin (rootCells qm).length, if (rootLabel qm c).testBit i.val then
      (r.getD c.val 0 : ℤ) else 0
    decide ((qm.loCap m i.val : ℤ) ≤ N ∧ N ≤ (qm.hiCap m i.val : ℤ))

def chooseRootCell (qm : QModel) (c : Fin (rootCells qm).length) : List (List ℕ) :=
  let m := rootLabel qm c
  (OneLow112.chooseRow (List.ofFn (rootMax qm m)) (9 - bitCountN qm.m m)).filter
    (rootMixed qm m)

def rootDomains (qm : QModel) : Option (List (List (List ℕ))) :=
  let D := List.ofFn (chooseRootCell qm)
  if D.any List.isEmpty then none else some D

variable {qm : QModel} {A : Fin 25 → Fin 25 → ℤ}
  {α : Fin qm.m ≃ {u // u ∈ lowVertices A}}
  {β : Fin qm.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem high_edges_low_common (hR : RealizedQuot qm A α β) (v w : Fin qm.n)
    (he : A (β v).1 (β w).1 = 1) :
    bitCountN qm.m (qm.M.getD v.val 0 &&& qm.M.getD w.val 0) ≤ 2 := by
  have hc := hR.hA.red_cap _ _ he
  have hsum : (∑ z ∈ lowVertices A, A (β v).1 z * A z (β w).1) ≤ common A (β v).1 (β w).1 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro x _ _
    rcases hR.hA.binary (β v).1 x with h|h <;>
      rcases hR.hA.binary x (β w).1 with k|k <;> simp [h,k]
  have hlow : (∑ z ∈ lowVertices A, A (β v).1 z * A z (β w).1) =
      (bitCountN qm.m (qm.M.getD v.val 0 &&& qm.M.getD w.val 0) : ℤ) := by
    rw [sum_over_L α, bitCountN_eq_sum]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hR.hA.symm (β v).1 (α i).1, hR.hM_spec i v, hR.hM_spec i w, Nat.testBit_and]
    cases (qm.M.getD v.val 0).testBit i.val <;>
      cases (qm.M.getD w.val 0).testBit i.val <;> simp
  omega

theorem rootCounts_capacity (hR : RealizedQuot qm A α β) (v : Fin qm.n)
    (c : Fin (rootCells qm).length) :
    (highCounts (qm := qm) β (rootCells qm) v).getD c.val 0 ≤
      rootMax qm (qm.M.getD v.val 0) c := by
  let S := bitmaskToFinset qm.n ((rootCells qm).getD c.val 0)
  let R := fun w : Fin qm.n => A (β v).1 (β w).1 = 1
  have count : (highCounts (qm := qm) β (rootCells qm) v).getD c.val 0 =
      (S.filter R).card := by
    simp only [highCounts, rowCountVec, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem c.isLt, Option.map_some, Option.getD_some, S, R,
      bitmaskToFinset, Finset.filter_filter, Bool.and_eq_true, decide_eq_true_eq]
  rw [count, rootMax, ← card_bitmaskToFinset qm.n ((rootCells qm).getD c.val 0)]
  split
  · split
    · rename_i hm
      have hlt : (S.filter R).card < S.card := by
        apply Finset.card_lt_card
        apply Finset.filter_ssubset.mpr
        exact ⟨v, mem_bitmaskToFinset.mpr ((rootCells_hit qm c v).mpr hm),
          fun h => red_ne hR.hA h rfl⟩
      exact Nat.le_sub_one_of_lt hlt
    · exact Finset.card_le_card (Finset.filter_subset _ _)
  · rename_i hbad
    suffices S.filter R = ∅ by simp [this]
    apply Finset.eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨hcell, hr⟩ := Finset.mem_filter.mp hw
    rw [(rootCells_hit qm c w).mp (mem_bitmaskToFinset.mp hcell)] at hbad
    exact hbad (high_edges_low_common hR v w hr)

theorem rootCounts_sum (hR : RealizedQuot qm A α β) (v : Fin qm.n) :
    (highCounts (qm := qm) β (rootCells qm) v).sum =
      9 - bitCountN qm.m (qm.M.getD v.val 0) := by
  let r := highCounts (qm := qm) β (rootCells qm) v
  have hl : r.length = (rootCells qm).length := List.length_map _
  have he : List.ofFn (fun c : Fin (rootCells qm).length => r.getD c.val 0) = r := by
    apply List.ext_getElem
    · rw [List.length_ofFn, hl]
    · intro i hi hj
      simp [List.getD_eq_getElem?_getD, hj]
  have h := counts_degree hR hR.partition v
  have hh : (r.sum : ℤ) = ∑ c : Fin (rootCells qm).length, (r.getD c.val 0 : ℤ) := by
    calc
      (r.sum : ℤ) = ((List.ofFn (fun c : Fin (rootCells qm).length => r.getD c.val 0)).sum : ℤ) :=
        congrArg (fun l : List ℕ => (l.sum : ℤ)) he.symm
      _ = _ := by rw [Fin.sum_ofFn, Nat.cast_sum]
  change r.sum = _
  rw [← hh] at h
  omega

theorem highCounts_mem_chooseRootCell (hR : RealizedQuot qm A α β)
    (c : Fin (rootCells qm).length) (v : Fin qm.n)
    (hv : ((rootCells qm).getD c.val 0).testBit v.val = true) :
    highCounts (qm := qm) β (rootCells qm) v ∈ chooseRootCell qm c := by
  unfold chooseRootCell
  rw [(rootCells_hit qm c v).mp hv]
  apply List.mem_filter.mpr
  constructor
  · apply OneLow112.mem_chooseRow
    · simp [highCounts, rowCountVec]
    · intro i hi
      rw [List.length_ofFn] at hi
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi,
        Option.getD_some] using rootCounts_capacity hR v ⟨i, hi⟩
    · exact rootCounts_sum hR v
  · apply List.all_eq_true.mpr
    intro i _
    exact decide_eq_true (rootCounts_mixed_bounds hR v i)

theorem rootDomains_realized (hR : RealizedQuot qm A α β) :
    ∃ D, rootDomains qm = some D ∧ D.length = (rootCells qm).length ∧
      ∀ (c : Fin (rootCells qm).length) (v : Fin qm.n),
        ((rootCells qm).getD c.val 0).testBit v.val = true →
        highCounts (qm := qm) β (rootCells qm) v ∈ D.getD c.val [] := by
  let D := List.ofFn (chooseRootCell qm)
  have good : ¬ D.any List.isEmpty = true := by
    intro h
    obtain ⟨r, hr, hempty⟩ := List.any_eq_true.mp h
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨v, hv⟩ := rootCells_inhabited qm c
    have hm := highCounts_mem_chooseRootCell hR c v hv
    simp only [List.isEmpty_iff] at hempty
    simp [hempty] at hm
  refine ⟨D, if_neg good, List.length_ofFn, ?_⟩
  intro c v hv
  simpa only [D, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos c.isLt,
    Option.getD_some] using highCounts_mem_chooseRootCell hR c v hv

/-- Both edge counts enter the same checked initial state. There is no design
index or normalization hypothesis on this statement. -/
theorem exists_realizedRoot (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 110 ∨ redEdgeCount A = 111) :
    ∃ (q : QModel) (a : Fin q.m ≃ {u // u ∈ lowVertices A})
      (b : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) (D : List (List (List ℕ))),
      RealizedQuot q A a b ∧ cellsPartition q.n (rootCells q) ∧
      rootDomains q = some D ∧ D.length = (rootCells q).length ∧
      ∀ (c : Fin (rootCells q).length) (v : Fin q.n),
        ((rootCells q).getD c.val 0).testBit v.val = true →
        rootLabel q c = q.M.getD v.val 0 ∧
        highCounts (qm := q) b (rootCells q) v ∈ D.getD c.val [] := by
  obtain ⟨q, a, b, hr⟩ := exists_realizedQuot h degrees edges
  obtain ⟨D, hd, hl, hm⟩ := rootDomains_realized hr
  exact ⟨q, a, b, D, hr, hr.partition, hd, hl,
    fun c v hv => ⟨(rootCells_hit q c v).mp hv, hm c v hv⟩⟩

end LeapsInBounds.Proofs.BookRamseyDefectQuotient

