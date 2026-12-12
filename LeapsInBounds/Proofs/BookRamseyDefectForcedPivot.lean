module
public import LeapsInBounds.Proofs.BookRamseyDefectForced
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Forced
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
abbrev p : QModel := designs[31].model
abbrev pivot : Fin p.n := ⟨18,by decide⟩

/-- Only one root count vector survives at the mask-22 pivot. -/
theorem counts {A : Fin 25 → Fin 25 → ℤ}
    {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
    {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}
    (h : RealizedQuot p A a b) :
    highCounts (qm := p) b (rootCells p) pivot = [2,0,0,0,1,0,1,1,0,1,0,0,0] := by
  let r := fun j : Fin 20 => A (b pivot).1 (b j).1
  have hd := high_deg_eq_9 h.hdeg b pivot
  obtain ⟨hl,hc⟩ := low_high_disjoint_cover A
  unfold deg at hd
  have hs := Finset.sum_union hl (f := A (b pivot).1)
  rw [hc] at hs
  rw [hs, mv_deg_eq h pivot, sum_over_H b,Fin.sum_univ_def] at hd
  change 3 + (r 0 + (r 1 + (r 2 + (r 3 + (r 4 + (r 5 + (r 6 + (r 7 + (r 8 + (r 9 + (r 10 + (r 11 + (r 12 + (r 13 + (r 14 + (r 15 + (r 16 + (r 17 + (r 18 + (r 19 + (0))))))))))))))))))))) = 9 at hd
  have m0 := (mixed_count_bounds h ⟨0,by decide⟩ pivot).2
  rw [Fin.sum_univ_def] at m0
  change 0 + (0 + (r 2 + (0 + (0 + (r 5 + (0 + (0 + (0 + (0 + (r 10 + (r 11 + (0 + (0 + (0 + (0 + (0 + (r 17 + (0 + (0 + (0)))))))))))))))))))) ≤ 1 at m0
  have m1 := (mixed_count_bounds h ⟨1,by decide⟩ pivot).2
  rw [Fin.sum_univ_def] at m1
  change 0 + (0 + (0 + (r 3 + (r 4 + (r 5 + (0 + (0 + (r 8 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (r 18 + (0 + (0)))))))))))))))))))) ≤ 0 at m1
  have m2 := (mixed_count_bounds h ⟨2,by decide⟩ pivot).2
  rw [Fin.sum_univ_def] at m2
  change 0 + (0 + (0 + (0 + (0 + (0 + (r 6 + (r 7 + (r 8 + (0 + (0 + (0 + (r 12 + (r 13 + (0 + (0 + (0 + (0 + (r 18 + (0 + (0)))))))))))))))))))) ≤ 1 at m2
  have m3 := (mixed_count_bounds h ⟨3,by decide⟩ pivot).2
  rw [Fin.sum_univ_def] at m3
  change 0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (r 9 + (r 10 + (r 11 + (r 12 + (r 13 + (0 + (0 + (0 + (0 + (0 + (r 19 + (0)))))))))))))))))))) ≤ 2 at m3
  have lo3 := (mixed_count_bounds h ⟨3,by decide⟩ pivot).1
  rw [Fin.sum_univ_def] at lo3
  change 2 ≤ 0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (r 9 + (r 10 + (r 11 + (r 12 + (r 13 + (0 + (0 + (0 + (0 + (0 + (r 19 + (0)))))))))))))))))))) at lo3
  have m4 := (mixed_count_bounds h ⟨4,by decide⟩ pivot).2
  rw [Fin.sum_univ_def] at m4
  change 0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (r 14 + (r 15 + (r 16 + (r 17 + (r 18 + (r 19 + (0)))))))))))))))))))) ≤ 1 at m4
  have b0 : 0 ≤ r 0 ∧ r 0 ≤ 1 := by
    have : r 0 = 0 ∨ r 0 = 1 := h.hA.binary _ _
    omega
  have b1 : 0 ≤ r 1 ∧ r 1 ≤ 1 := by
    have : r 1 = 0 ∨ r 1 = 1 := h.hA.binary _ _
    omega
  have b2 : 0 ≤ r 2 ∧ r 2 ≤ 1 := by
    have : r 2 = 0 ∨ r 2 = 1 := h.hA.binary _ _
    omega
  have b3 : 0 ≤ r 3 ∧ r 3 ≤ 1 := by
    have : r 3 = 0 ∨ r 3 = 1 := h.hA.binary _ _
    omega
  have b4 : 0 ≤ r 4 ∧ r 4 ≤ 1 := by
    have : r 4 = 0 ∨ r 4 = 1 := h.hA.binary _ _
    omega
  have b5 : 0 ≤ r 5 ∧ r 5 ≤ 1 := by
    have : r 5 = 0 ∨ r 5 = 1 := h.hA.binary _ _
    omega
  have b6 : 0 ≤ r 6 ∧ r 6 ≤ 1 := by
    have : r 6 = 0 ∨ r 6 = 1 := h.hA.binary _ _
    omega
  have b7 : 0 ≤ r 7 ∧ r 7 ≤ 1 := by
    have : r 7 = 0 ∨ r 7 = 1 := h.hA.binary _ _
    omega
  have b8 : 0 ≤ r 8 ∧ r 8 ≤ 1 := by
    have : r 8 = 0 ∨ r 8 = 1 := h.hA.binary _ _
    omega
  have b9 : 0 ≤ r 9 ∧ r 9 ≤ 1 := by
    have : r 9 = 0 ∨ r 9 = 1 := h.hA.binary _ _
    omega
  have b10 : 0 ≤ r 10 ∧ r 10 ≤ 1 := by
    have : r 10 = 0 ∨ r 10 = 1 := h.hA.binary _ _
    omega
  have b11 : 0 ≤ r 11 ∧ r 11 ≤ 1 := by
    have : r 11 = 0 ∨ r 11 = 1 := h.hA.binary _ _
    omega
  have b12 : 0 ≤ r 12 ∧ r 12 ≤ 1 := by
    have : r 12 = 0 ∨ r 12 = 1 := h.hA.binary _ _
    omega
  have b13 : 0 ≤ r 13 ∧ r 13 ≤ 1 := by
    have : r 13 = 0 ∨ r 13 = 1 := h.hA.binary _ _
    omega
  have b14 : 0 ≤ r 14 ∧ r 14 ≤ 1 := by
    have : r 14 = 0 ∨ r 14 = 1 := h.hA.binary _ _
    omega
  have b15 : 0 ≤ r 15 ∧ r 15 ≤ 1 := by
    have : r 15 = 0 ∨ r 15 = 1 := h.hA.binary _ _
    omega
  have b16 : 0 ≤ r 16 ∧ r 16 ≤ 1 := by
    have : r 16 = 0 ∨ r 16 = 1 := h.hA.binary _ _
    omega
  have b17 : 0 ≤ r 17 ∧ r 17 ≤ 1 := by
    have : r 17 = 0 ∨ r 17 = 1 := h.hA.binary _ _
    omega
  have b18 : 0 ≤ r 18 ∧ r 18 ≤ 1 := by
    have : r 18 = 0 ∨ r 18 = 1 := h.hA.binary _ _
    omega
  have b19 : 0 ≤ r 19 ∧ r 19 ≤ 1 := by
    have : r 19 = 0 ∨ r 19 = 1 := h.hA.binary _ _
    omega
  have z18 : r 18 = 0 := h.hA.loopless _
  have z3 : r 3 = 0 := (h.hA.symm _ _).trans (missing 4 (3,18,22) (by decide) h)
  have z4 : r 4 = 0 := (h.hA.symm _ _).trans (missing 4 (4,18,22) (by decide) h)
  have z5 : r 5 = 0 := (h.hA.symm _ _).trans (missing 4 (5,18,7) (by decide) h)
  have z8 : r 8 = 0 := (h.hA.symm _ _).trans (missing 4 (8,18,6) (by decide) h)
  have z12 : r 12 = 0 := (h.hA.symm _ _).trans (missing 4 (12,18,30) (by decide) h)
  have z13 : r 13 = 0 := (h.hA.symm _ _).trans (missing 4 (13,18,30) (by decide) h)
  have z17 : r 17 = 0 := (h.hA.symm _ _).trans (missing 4 (17,18,19) (by decide) h)
  have z19 : r 19 = 0 := (missing 4 (18,19,23) (by decide) h)
  have hl0 : (highCounts (qm := p) b (rootCells p) pivot).length = 13 := by
    unfold highCounts rowCountVec
    rw [List.length_map]
    rfl
  apply List.ext_getElem
  · exact hl0
  intro j hj hk
  have h13 : j < 13 := by omega
  have le : j < (rootCells p).length := h13
  have hct := highCounts_eq_sum h (rootCells p) pivot ⟨j,le⟩
  apply Int.ofNat_inj.mp
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hct
  rw [hct]
  interval_cases j
  · rw [show bitmaskToFinset p.n ((rootCells p)[0]?.getD 0) =
        {(⟨0,by decide⟩ : Fin p.n),(⟨1,by decide⟩ : Fin p.n)} by decide +kernel]
    rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    change r 0 + (r 1) = 2
    omega
  · rw [show bitmaskToFinset p.n ((rootCells p)[1]?.getD 0) =
        {(⟨2,by decide⟩ : Fin p.n)} by decide +kernel]
    rw [Finset.sum_singleton]
    change r 2 = 0
    omega
  · rw [show bitmaskToFinset p.n ((rootCells p)[2]?.getD 0) =
        {(⟨3,by decide⟩ : Fin p.n),(⟨4,by decide⟩ : Fin p.n)} by decide +kernel]
    rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    change r 3 + (r 4) = 0
    omega
  · rw [show bitmaskToFinset p.n ((rootCells p)[3]?.getD 0) =
        {(⟨5,by decide⟩ : Fin p.n)} by decide +kernel]
    rw [Finset.sum_singleton]
    change r 5 = 0
    omega
  · rw [show bitmaskToFinset p.n ((rootCells p)[4]?.getD 0) =
        {(⟨6,by decide⟩ : Fin p.n),(⟨7,by decide⟩ : Fin p.n)} by decide +kernel]
    rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    change r 6 + (r 7) = 1
    omega
  · rw [show bitmaskToFinset p.n ((rootCells p)[5]?.getD 0) =
        {(⟨8,by decide⟩ : Fin p.n)} by decide +kernel]
    rw [Finset.sum_singleton]
    change r 8 = 0
    omega
  · rw [show bitmaskToFinset p.n ((rootCells p)[6]?.getD 0) =
        {(⟨9,by decide⟩ : Fin p.n)} by decide +kernel]
    rw [Finset.sum_singleton]
    change r 9 = 1
    omega
  · rw [show bitmaskToFinset p.n ((rootCells p)[7]?.getD 0) =
        {(⟨10,by decide⟩ : Fin p.n),(⟨11,by decide⟩ : Fin p.n)} by decide +kernel]
    rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    change r 10 + (r 11) = 1
    omega
  · rw [show bitmaskToFinset p.n ((rootCells p)[8]?.getD 0) =
        {(⟨12,by decide⟩ : Fin p.n),(⟨13,by decide⟩ : Fin p.n)} by decide +kernel]
    rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    change r 12 + (r 13) = 0
    omega
  · rw [show bitmaskToFinset p.n ((rootCells p)[9]?.getD 0) =
        {(⟨14,by decide⟩ : Fin p.n),(⟨15,by decide⟩ : Fin p.n),(⟨16,by decide⟩ : Fin p.n)} by decide +kernel]
    rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    change r 14 + (r 15 + (r 16)) = 1
    omega
  · rw [show bitmaskToFinset p.n ((rootCells p)[10]?.getD 0) =
        {(⟨17,by decide⟩ : Fin p.n)} by decide +kernel]
    rw [Finset.sum_singleton]
    change r 17 = 0
    omega
  · rw [show bitmaskToFinset p.n ((rootCells p)[11]?.getD 0) =
        {(⟨18,by decide⟩ : Fin p.n)} by decide +kernel]
    rw [Finset.sum_singleton]
    change r 18 = 0
    omega
  · rw [show bitmaskToFinset p.n ((rootCells p)[12]?.getD 0) =
        {(⟨19,by decide⟩ : Fin p.n)} by decide +kernel]
    rw [Finset.sum_singleton]
    change r 19 = 0
    omega
#print axioms counts
end Five.Forced
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
