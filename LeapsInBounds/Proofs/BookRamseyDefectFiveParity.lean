module

public import LeapsInBounds.Proofs.BookRamseyDefectSpectra

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

def emptyDouble : QModel :=
  ⟨5,1,[24,20,10,5,3],[0,0,0,0,0,3,5,6,6,9,9,10,12,12,17,17,18,18,20,24]⟩

/-- A high vertex with no attachment would have total attachment incidence
15 over its high neighbours. Each of those neighbours contributes 0 or 2. -/
theorem exclude_emptyDouble {A : Fin 25 → Fin 25 → ℤ}
    (a : Fin emptyDouble.m ≃ {u // u ∈ lowVertices A})
    (b : Fin emptyDouble.n ≃ {u // u ∈ Finset.univ \ lowVertices A})
    (hr : RealizedQuot emptyDouble A a b) : False := by
  let q := emptyDouble
  let v : Fin q.n := ⟨0, by decide⟩
  let R := fun w : Fin q.n => A (b v).1 (b w).1
  have bounds : ∀ i : Fin q.m, q.loCap 0 i.val = 3 ∧ q.hiCap 0 i.val = 3 := by
    unfold q; decide +kernel
  have each (i : Fin q.m) :
      (∑ w : Fin q.n, if (q.M.getD w.val 0).testBit i.val then R w else 0) = 3 := by
    have hx := mixed_count_bounds hr i v
    dsimp only at hx
    rw [show emptyDouble.M.getD v.val 0 = 0 from rfl] at hx
    have hb := bounds i
    unfold q at hb
    rw [hb.1, hb.2] at hx
    exact le_antisymm hx.2 hx.1
  have sizes : ∀ w : Fin q.n, bitCountN q.m (q.M.getD w.val 0) = 0 ∨
      bitCountN q.m (q.M.getD w.val 0) = 2 := by unfold q; decide +kernel
  have he : ∑ i : Fin q.m, (∑ w : Fin q.n,
      if (q.M.getD w.val 0).testBit i.val then R w else 0) = 15 := by
    simp_rw [each]
    change (∑ _i : Fin 5, (3:ℤ)) = 15
    decide +kernel
  rw [Finset.sum_comm] at he
  have ht : ∑ w : Fin q.n, (∑ i : Fin q.m,
      if (q.M.getD w.val 0).testBit i.val then R w else 0) =
      2 * ∑ w : Fin q.n, if bitCountN q.m (q.M.getD w.val 0) = 2 then R w else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have heq : (∑ i : Fin q.m, if (q.M.getD w.val 0).testBit i.val then R w else 0) =
        (bitCountN q.m (q.M.getD w.val 0) : ℤ) * R w := by
      rw [bitCountN_eq_sum, Nat.cast_sum, Finset.sum_mul]
      simp
    rw [heq]
    rcases sizes w with hw|hw <;> rw [hw] <;> simp
  omega

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

