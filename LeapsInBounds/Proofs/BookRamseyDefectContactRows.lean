module
public import LeapsInBounds.Proofs.BookRamseyDefectContact
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Forced
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
  {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}


def choices : List (List ℕ) := [[0,1,1,0,1,0,1,1,0,2,0,0,0],
  [1,1,1,0,0,0,0,1,1,2,0,0,0],
  [1,1,1,0,1,0,0,1,0,1,0,0,1]]

theorem three (h : RealizedQuot p A a b) :
    highCounts (qm := p) b (rootCells p) partner ∈ choices := by
  let y := highCounts (qm := p) b (rootCells p) partner
  let r := fun j : ℕ => (y.getD j 0 : ℤ)
  have len : y.length = 13 := by
    unfold y highCounts rowCountVec
    rw [List.length_map]
    rfl
  have hd := counts_degree h h.partition partner
  rw [Fin.sum_univ_def] at hd
  change r 0 + (r 1 + (r 2 + (r 3 + (r 4 + (r 5 + (r 6 + (r 7 + (r 8 + (r 9 + (r 10 + (r 11 + (r 12 + (0))))))))))))) = 7 at hd
  have m0 := (contact h).2 ⟨0,by decide⟩
  rw [mixed h,Fin.sum_univ_def] at m0
  change 2 - (0 + (r 1 + (0 + (r 3 + (0 + (0 + (0 + (r 7 + (0 + (0 + (r 10 + (0 + (0 + (0)))))))))))))) = 0 at m0
  have m1 := (contact h).2 ⟨1,by decide⟩
  rw [mixed h,Fin.sum_univ_def] at m1
  change 1 - (0 + (0 + (r 2 + (r 3 + (0 + (r 5 + (0 + (0 + (0 + (0 + (0 + (r 11 + (0 + (0)))))))))))))) = 0 at m1
  have m2 := (contact h).2 ⟨2,by decide⟩
  rw [mixed h,Fin.sum_univ_def] at m2
  change 1 - (0 + (0 + (0 + (0 + (r 4 + (r 5 + (0 + (0 + (r 8 + (0 + (0 + (r 11 + (0 + (0)))))))))))))) = 0 at m2
  have m3 := (contact h).2 ⟨3,by decide⟩
  rw [mixed h,Fin.sum_univ_def] at m3
  change 2 - (0 + (0 + (0 + (0 + (0 + (0 + (r 6 + (r 7 + (r 8 + (0 + (0 + (0 + (r 12 + (0)))))))))))))) = 0 at m3
  have m4 := (contact h).2 ⟨4,by decide⟩
  rw [mixed h,Fin.sum_univ_def] at m4
  change 2 - (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (r 9 + (r 10 + (r 11 + (r 12 + (0)))))))))))))) = 0 at m4
  have he : A (b pivot).1 (b partner).1 = 0 :=
    (h.hA.symm _ _).trans (missing 4 (8,18,6) (by decide) h)
  have hi := (counts_deficit_interval h h.partition pivot partner (by decide)).2
  rw [counts h, he, (contact h).1] at hi
  unfold pairLower at hi
  rw [Fin.sum_univ_def] at hi
  change 1 ≤ 2 - (max 0 (2 + r 0 - 2) + (max 0 (0 + r 1 - 1) + (max 0 (0 + r 2 - 2) + (max 0 (0 + r 3 - 1) + (max 0 (1 + r 4 - 2) + (max 0 (0 + r 5 - 0) + (max 0 (1 + r 6 - 1) + (max 0 (1 + r 7 - 2) + (max 0 (0 + r 8 - 2) + (max 0 (1 + r 9 - 3) + (max 0 (0 + r 10 - 1) + (max 0 (0 + r 11 - 0) + (max 0 (0 + r 12 - 1) + (0)))))))))))))) at hi
  have nonneg (i : ℕ) : 0 ≤ r i := Int.natCast_nonneg _
  have n0 := nonneg 0
  have n1 := nonneg 1
  have n2 := nonneg 2
  have n3 := nonneg 3
  have n4 := nonneg 4
  have n5 := nonneg 5
  have n6 := nonneg 6
  have n7 := nonneg 7
  have n8 := nonneg 8
  have n9 := nonneg 9
  have n10 := nonneg 10
  have n11 := nonneg 11
  have n12 := nonneg 12
  have bound : r 0 + r 6 ≤ 1 ∧ r 0 + r 6 + r 7 ≤ 2 ∧
      r 0 + r 6 + r 4 ≤ 2 ∧ r 0 + r 6 + r 9 ≤ 3 := by
    have x0 := le_max_left (0 : ℤ) (2 + r 0 - 2)
    have x1 := le_max_left (0 : ℤ) (0 + r 1 - 1)
    have x2 := le_max_left (0 : ℤ) (0 + r 2 - 2)
    have x3 := le_max_left (0 : ℤ) (0 + r 3 - 1)
    have x4 := le_max_left (0 : ℤ) (1 + r 4 - 2)
    have x5 := le_max_left (0 : ℤ) (0 + r 5 - 0)
    have x6 := le_max_left (0 : ℤ) (1 + r 6 - 1)
    have x7 := le_max_left (0 : ℤ) (1 + r 7 - 2)
    have x8 := le_max_left (0 : ℤ) (0 + r 8 - 2)
    have x9 := le_max_left (0 : ℤ) (1 + r 9 - 3)
    have x10 := le_max_left (0 : ℤ) (0 + r 10 - 1)
    have x11 := le_max_left (0 : ℤ) (0 + r 11 - 0)
    have x12 := le_max_left (0 : ℤ) (0 + r 12 - 1)
    have w0 := le_max_right (0 : ℤ) (2 + r 0 - 2)
    have w4 := le_max_right (0 : ℤ) (1 + r 4 - 2)
    have w6 := le_max_right (0 : ℤ) (1 + r 6 - 1)
    have w7 := le_max_right (0 : ℤ) (1 + r 7 - 2)
    have w9 := le_max_right (0 : ℤ) (1 + r 9 - 3)
    omega
  clear hi
  have hc := rootCounts_capacity h partner ⟨1,by decide⟩
  have c1 : r 1 ≤ 1 := Int.ofNat_le.mpr hc
  have cap5 := rootCounts_capacity h partner ⟨5,by decide⟩
  have c5 : r 5 ≤ 0 := Int.ofNat_le.mpr cap5
  have cap12 := rootCounts_capacity h partner ⟨12,by decide⟩
  have c12 : r 12 ≤ 1 := Int.ofNat_le.mpr cap12
  have choose : r 0 = 0 ∨ (r 0 = 1 ∧ r 12 = 0) ∨ (r 0 = 1 ∧ r 12 = 1) := by omega
  change y ∈ choices
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false]
  rcases choose with h0|h0|h0
  · left
    apply List.ext_getElem
    · exact len
    intro j hj hk
    have lt : j < 13 := by omega
    apply Int.ofNat_inj.mp
    rw [show (y[j] : ℤ) = r j by simp only [r,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]; rfl]
    interval_cases j <;> dsimp <;> omega
  · right
    left
    apply List.ext_getElem
    · exact len
    intro j hj hk
    have lt : j < 13 := by omega
    apply Int.ofNat_inj.mp
    rw [show (y[j] : ℤ) = r j by simp only [r,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]; rfl]
    interval_cases j <;> dsimp <;> omega
  · right
    right
    apply List.ext_getElem
    · exact len
    intro j hj hk
    have lt : j < 13 := by omega
    apply Int.ofNat_inj.mp
    rw [show (y[j] : ℤ) = r j by simp only [r,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]; rfl]
    interval_cases j <;> dsimp <;> omega

#print axioms three
end Five.Forced
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
