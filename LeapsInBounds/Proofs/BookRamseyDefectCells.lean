module

public import LeapsInBounds.Proofs.BookRamseyDefectRows

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient

open LeapsInBounds.Proofs.BookRamseyMaxNine

/-! Group highs in first-occurrence order. The same index selects a label in
`rootLabels` and its exact fibre in `rootCells`. No sorting of vertices is assumed. -/

def maskOfCond (n : ℕ) (f : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range n, if f i then 2 ^ i else 0

theorem testBit_maskOfCond (n : ℕ) (f : ℕ → Bool) (w : ℕ) :
    (maskOfCond n f).testBit w = if w < n then f w else false :=
  BookRamseyOneLow112.testBit_sum_pow2_8 f n w

theorem maskOfCond_lt (n : ℕ) (f : ℕ → Bool) : maskOfCond n f < 2 ^ n := by
  unfold maskOfCond
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; split <;> omega

def rootLabels (qm : QModel) : List ℕ :=
  ((List.range qm.n).map fun v => qm.M.getD v 0).eraseDups

def rootCells (qm : QModel) : List ℕ :=
  (rootLabels qm).map fun mv => maskOfCond qm.n (fun v => qm.M.getD v 0 == mv)

private theorem eraseDups_nodup_nat (xs : List ℕ) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], eraseDups_nodup_nat _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem rootLabels_nodup (qm : QModel) : (rootLabels qm).Nodup :=
  eraseDups_nodup_nat _

theorem rootLabels_mem (qm : QModel) (m : ℕ) :
    m ∈ rootLabels qm ↔ ∃ v : Fin qm.n, qm.M.getD v.val 0 = m := by
  simp only [rootLabels, List.mem_eraseDups, List.mem_map, List.mem_range]
  exact ⟨fun ⟨v, h, he⟩ => ⟨⟨v,h⟩, he⟩, fun ⟨v, he⟩ => ⟨v.val, v.isLt, he⟩⟩

@[simp] theorem rootCells_length (qm : QModel) :
    (rootCells qm).length = (rootLabels qm).length := List.length_map _

def rootLabel (qm : QModel) (c : Fin (rootCells qm).length) : ℕ :=
  (rootLabels qm).getD c.val 0

theorem rootCells_hit (qm : QModel) (c : Fin (rootCells qm).length) (v : Fin qm.n) :
    ((rootCells qm).getD c.val 0).testBit v.val = true ↔
      rootLabel qm c = qm.M.getD v.val 0 := by
  have hc : c.val < (rootLabels qm).length := by simpa using c.isLt
  unfold rootLabel rootCells
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc,
    Option.map_some, Option.getD_some, testBit_maskOfCond, if_pos v.isLt, beq_iff_eq]
  exact eq_comm

theorem rootCells_inhabited (qm : QModel) (c : Fin (rootCells qm).length) :
    ∃ v : Fin qm.n, ((rootCells qm).getD c.val 0).testBit v.val = true := by
  have hc : c.val < (rootLabels qm).length := by simpa using c.isLt
  obtain ⟨v, hv⟩ := (rootLabels_mem qm _).mp (List.getElem_mem hc)
  refine ⟨v, (rootCells_hit qm c v).mpr ?_⟩
  simpa [rootLabel, List.getD_eq_getElem?_getD, hc] using hv.symm

theorem rootCells_unique (qm : QModel) (v : Fin qm.n) :
    ∃! c : Fin (rootCells qm).length, ((rootCells qm).getD c.val 0).testBit v.val = true := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ((rootLabels_mem qm _).mpr ⟨v, rfl⟩)
  refine ⟨⟨i, by simpa using hi⟩, (rootCells_hit qm _ v).mpr ?_, ?_⟩
  · simpa [rootLabel, List.getD_eq_getElem?_getD, hi] using he
  · intro j hj
    have hj' : j.val < (rootLabels qm).length := by simpa using j.isLt
    have h := (rootCells_hit qm j v).mp hj
    apply Fin.ext
    exact (rootLabels_nodup qm).getElem_inj_iff.mp
      (show (rootLabels qm)[j.val] = (rootLabels qm)[i] by
        simpa [rootLabel, List.getD_eq_getElem?_getD, hj', he] using h)

theorem rootCells_partition (qm : QModel) (hn : 0 < qm.n) :
    cellsPartition qm.n (rootCells qm) := by
  refine ⟨?_, ?_, rootCells_unique qm⟩
  · obtain ⟨c, _⟩ := (rootCells_unique qm ⟨0, hn⟩).exists
    intro hempty
    have hp : 0 < (rootCells qm).length := Nat.zero_lt_of_lt c.isLt
    simp [hempty] at hp
  · intro m hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    obtain ⟨v, hv⟩ := (rootLabels_mem qm l).mp hl
    refine ⟨?_, maskOfCond_lt _ _⟩
    intro he
    have h := testBit_maskOfCond qm.n (fun w => qm.M.getD w 0 == l) v.val
    rw [he, Nat.zero_testBit, if_pos v.isLt, hv, beq_self_eq_true] at h
    contradiction

variable {qm : QModel} {A : Fin 25 → Fin 25 → ℤ}
  {α : Fin qm.m ≃ {u // u ∈ lowVertices A}}
  {β : Fin qm.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem RealizedQuot.partition (hR : RealizedQuot qm A α β) :
    cellsPartition qm.n (rootCells qm) := by
  have := hR.hm_bounds
  exact rootCells_partition qm (by unfold QModel.n; omega)

theorem rootCounts_mixed_bounds (hR : RealizedQuot qm A α β)
    (v : Fin qm.n) (i : Fin qm.m) :
    let mv := qm.M.getD v.val 0
    let N := ∑ c : Fin (rootCells qm).length, if (rootLabel qm c).testBit i.val then
      ((highCounts (qm := qm) β (rootCells qm) v).getD c.val 0 : ℤ) else 0
    (qm.loCap mv i.val : ℤ) ≤ N ∧ N ≤ (qm.hiCap mv i.val : ℤ) :=
  counts_mixed_bounds hR hR.partition v i (rootLabel qm)
    (fun c w => (rootCells_hit qm c w).mp)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient

