module

public import LeapsInBounds.Proofs.BookRamseyDefectQuotient

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted

/-! A selected set of low vertices covers all high neighbours of v
except those missing the entire set. Count each covered neighbour at least
once in the mixed upper bounds. This cut does not depend on design order. -/

def misses (qm : QModel) (s : ℕ) (w : Fin qm.n) : Bool :=
  !(List.finRange qm.m).any fun i => s.testBit i.val && (qm.M.getD w.val 0).testBit i.val

def cutBudget (qm : QModel) (v : Fin qm.n) (s : ℕ) : ℕ :=
  let mv := qm.M.getD v.val 0
  bitCountN qm.m mv +
    ((List.finRange qm.n).map fun w => if misses qm s w then 1 else 0).sum +
    ((List.finRange qm.m).map fun i => if s.testBit i.val then qm.hiCap mv i.val else 0).sum

variable {qm : QModel} {A : Fin 25 → Fin 25 → ℤ}
  {α : Fin qm.m ≃ {u // u ∈ lowVertices A}}
  {β : Fin qm.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem RealizedQuot.cutBudget_ge (hR : RealizedQuot qm A α β) (v : Fin qm.n) (s : ℕ) :
    9 ≤ cutBudget qm v s := by
  let a := fun w : Fin qm.n => A (β v).1 (β w).1
  let f := fun (w : Fin qm.n) (i : Fin qm.m) =>
    if s.testBit i.val then
      if (qm.M.getD w.val 0).testBit i.val then a w else 0
    else 0
  have ha (w : Fin qm.n) : a w = 0 ∨ a w = 1 := hR.hA.binary _ _
  have hf (w : Fin qm.n) (i : Fin qm.m) : 0 ≤ f w i := by
    unfold f
    have := ha w
    split_ifs <;> omega
  have hw (w : Fin qm.n) : a w ≤
      (if misses qm s w then 1 else 0) + ∑ i : Fin qm.m, f w i := by
    have := ha w
    split
    · have hp := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hf w i)
      omega
    · rename_i hmiss
      have hx : (List.finRange qm.m).any (fun i =>
          s.testBit i.val && (qm.M.getD w.val 0).testBit i.val) = true := by
        by_contra h
        exact hmiss (by simp only [misses, Bool.eq_false_iff.mpr h, Bool.not_false])
      obtain ⟨i, _, hit⟩ := List.any_eq_true.mp hx
      simp only [Bool.and_eq_true] at hit
      obtain ⟨hs, hb⟩ := hit
      have hl := Finset.single_le_sum (f := f w)
        (fun j _ => hf w j) (Finset.mem_univ i)
      rw [zero_add]
      have he : f w i = a w := by simp only [f, hs, hb, ↓reduceIte]
      exact he ▸ hl
  have hu (i : Fin qm.m) : (∑ w, f w i) ≤
      (if s.testBit i.val then (qm.hiCap (qm.M.getD v.val 0) i.val : ℤ) else 0) := by
    cases hs : s.testBit i.val
    · simp [f, hs]
    · simpa only [f, hs, ↓reduceIte, a] using (mixed_count_bounds hR i v).2
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hw w)
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := f)] at hh
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  have hd := high_deg_eq_9 hR.hdeg β v
  obtain ⟨hdj, hcov⟩ := low_high_disjoint_cover A
  unfold deg at hd
  have splitDeg := Finset.sum_union hdj (f := A (β v).1)
  rw [hcov] at splitDeg
  rw [splitDeg, mv_deg_eq hR v, sum_over_H β] at hd
  have hcut : (9 : ℤ) ≤ (cutBudget qm v s : ℤ) := by
    unfold cutBudget
    dsimp only
    rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
    push_cast
    unfold a at hh
    omega
  exact_mod_cast hcut

/-- Keys g,j refer to the rows of 1bca0fc:.scratch_m5/designs.txt.
The theorem permits arbitrary g in the realized quotient. -/
structure CutCase where
  g : ℕ
  j : ℕ
  K : List ℕ
  M : List ℕ
  v : Fin 20
  s : ℕ

def CutCase.model (t : CutCase) (g : ℕ) : QModel := ⟨5, g, t.K, t.M⟩

def cutCases : List CutCase := [
  ⟨0, 2, [30,17,9,5,3], [0,1,2,2,3,4,4,5,6,8,8,8,10,12,16,16,16,18,20,25], 19, 31⟩,
  ⟨0, 3, [30,17,9,5,3], [1,2,2,2,4,4,4,5,6,8,8,8,8,11,16,16,16,17,18,28], 13, 31⟩,
  ⟨0, 4, [30,17,9,5,3], [0,1,2,2,3,4,4,4,6,8,8,8,10,13,16,16,17,18,20,24], 13, 15⟩,
  ⟨0, 5, [30,17,9,5,3], [1,2,2,2,4,4,4,5,6,8,8,8,9,10,16,16,16,16,19,28], 18, 31⟩,
  ⟨0, 6, [30,17,9,5,3], [1,1,2,2,2,4,4,4,6,8,8,8,10,13,16,16,16,19,20,24], 13, 31⟩,
  ⟨0, 7, [30,17,9,5,3], [1,1,2,2,2,4,4,4,7,8,8,8,10,12,16,16,16,18,20,25], 8, 31⟩,
  ⟨1, 14, [24,20,10,5,3], [0,0,2,2,3,4,4,5,6,8,8,9,9,12,16,16,17,17,18,30], 19, 30⟩,
  ⟨1, 15, [24,20,10,5,3], [0,1,2,2,3,4,4,4,6,8,8,8,9,13,16,16,17,17,18,30], 19, 30⟩,
  ⟨1, 16, [24,20,10,5,3], [1,1,2,2,2,4,4,4,6,8,8,8,9,13,16,16,16,17,19,30], 19, 31⟩,
  ⟨1, 17, [24,20,10,5,3], [0,1,2,2,2,4,4,4,7,8,8,9,9,12,16,16,17,17,18,30], 19, 30⟩,
  ⟨2, 4, [26,21,10,5,3], [0,1,1,2,2,2,4,4,6,8,9,9,12,12,16,16,16,17,22,24], 18, 23⟩,
  ⟨2, 6, [26,21,10,5,3], [1,1,1,2,2,2,4,4,6,8,8,9,12,12,16,16,16,16,22,25], 18, 23⟩,
  ⟨2, 8, [26,21,10,5,3], [0,0,1,1,2,2,4,6,6,8,9,9,12,12,16,16,16,19,20,24], 17, 23⟩,
  ⟨2, 9, [26,21,10,5,3], [0,1,1,2,2,4,4,6,6,8,8,9,9,12,16,16,16,16,19,28], 18, 23⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem cutCases_checked : cutCases.all (fun t => decide (cutBudget (t.model 0) t.v t.s < 9)) = true := by
  decide +kernel

theorem exclude_cutCases (t : CutCase) (ht : t ∈ cutCases) (g : ℕ)
    (a : Fin (t.model g).m ≃ {u // u ∈ lowVertices A})
    (b : Fin (t.model g).n ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot (t.model g) A a b := by
  intro hr
  have h : cutBudget (t.model 0) t.v t.s < 9 :=
    of_decide_eq_true (List.all_eq_true.mp cutCases_checked t ht)
  exact Nat.not_lt_of_le (hr.cutBudget_ge t.v t.s) h

end LeapsInBounds.Proofs.BookRamseyDefectQuotient

