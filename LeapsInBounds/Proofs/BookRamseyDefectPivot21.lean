module
public import LeapsInBounds.Proofs.BookRamseyDefectPivotFan

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Duo.P21

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

private abbrev q := Five.designs[27].model
variable {A : Fin 25 → Fin 25 → ℤ}
    {a : Fin 5 ≃ {u // u ∈ lowVertices A}}
    {b : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def left : List (List ℕ) := [
  [1,1,1,0,1,0,1,0,1,1,0,0,0,0],
  [2,0,0,0,1,1,1,1,0,1,0,0,0,0],
  [2,0,1,0,1,0,0,1,1,1,0,0,0,0],
  [2,0,1,0,1,0,1,0,1,1,0,0,0,0],
  [2,0,1,0,1,0,1,1,0,0,0,0,1,0],
  [2,1,0,0,0,1,1,0,1,1,0,0,0,0],
  [2,1,0,0,1,0,1,0,1,1,0,0,0,0],
  [2,1,0,0,1,1,1,0,0,0,0,0,0,1],
  [2,1,1,0,0,0,0,0,2,1,0,0,0,0],
  [2,1,1,0,0,0,1,0,1,0,0,0,1,0],
  [2,1,1,0,1,0,0,0,1,0,0,0,0,1],
  [3,0,0,0,0,1,0,1,1,1,0,0,0,0],
  [3,0,0,0,0,1,1,0,1,1,0,0,0,0],
  [3,0,0,0,0,1,1,1,0,0,0,0,1,0],
  [3,0,0,0,1,0,0,1,1,1,0,0,0,0],
  [3,0,0,0,1,0,1,0,1,1,0,0,0,0],
  [3,0,0,0,1,0,1,1,0,0,0,0,1,0],
  [3,0,0,0,1,1,0,1,0,0,0,0,0,1],
  [3,0,0,0,1,1,1,0,0,0,0,0,0,1],
  [3,0,1,0,0,0,0,0,2,1,0,0,0,0],
  [3,0,1,0,0,0,0,1,1,0,0,0,1,0],
  [3,0,1,0,0,0,1,0,1,0,0,0,1,0],
  [3,0,1,0,1,0,0,0,1,0,0,0,0,1],
  [3,1,0,0,0,0,0,0,2,1,0,0,0,0],
  [3,1,0,0,0,0,1,0,1,0,0,0,1,0],
  [3,1,0,0,0,1,0,0,1,0,0,0,0,1],
  [3,1,0,0,1,0,0,0,1,0,0,0,0,1]]

private def leftTest (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : ℕ) : Bool :=
  accept left [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (decide (
    x0 ≤ 3 ∧
    x4 ≤ 1 ∧
    x6 ≤ 1 ∧
    x9 ≤ 2 ∧
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 = 7 ∧
    (0 ≤ x1 + x3 + x7 + x10 ∧ x1 + x3 + x7 + x10 ≤ 1) ∧
    (0 ≤ x2 + x3 + x5 + x11 ∧ x2 + x3 + x5 + x11 ≤ 1) ∧
    (2 ≤ x4 + x5 + x8 + x12 ∧ x4 + x5 + x8 + x12 ≤ 2) ∧
    (2 ≤ x6 + x7 + x8 + x13 ∧ x6 + x7 + x8 + x13 ≤ 2) ∧
    (1 ≤ x9 + x10 + x11 + x12 + x13 ∧ x9 + x10 + x11 + x12 + x13 ≤ 1)))

private theorem leftOk :
    (free 1 fun x1 =>
    (free 1 fun x2 =>
    (free 0 fun x3 =>
    (free 2 fun x5 =>
    (free 2 fun x7 =>
    (free 2 fun x8 =>
    (free 0 fun x10 =>
    (free 0 fun x11 =>
    (free 1 fun x12 =>
    (free 1 fun x13 =>
      leftTest (7 - (x1 + x2 + x3 + (2 - (x5 + x8 + x12)) + x5 + (2 - (x7 + x8 + x13)) + x7 + x8 + (1 - (x10 + x11 + x12 + x13)) + x10 + x11 + x12 + x13))
      x1 x2 x3 (2 - (x5 + x8 + x12)) x5 (2 - (x7 + x8 + x13)) x7 x8 (1 - (x10 + x11 + x12 + x13)) x10 x11 x12 x13)))))))))) = true := by decide +kernel

private theorem leftPure (row : List ℕ) (len : row.length = 14)
    (hd : (∑ j : Fin 14, (row.getD j.val 0 : ℤ)) = 7)
    (aux0 : let N := ∑ j : Fin 14, if (([0,1,2,3,4,6,8,9,12,16,17,18,20,24] : List ℕ).getD j.val 0).testBit 0 then (row.getD j.val 0 : ℤ) else 0; 0 ≤ N ∧ N ≤ 1)
    (aux1 : let N := ∑ j : Fin 14, if (([0,1,2,3,4,6,8,9,12,16,17,18,20,24] : List ℕ).getD j.val 0).testBit 1 then (row.getD j.val 0 : ℤ) else 0; 0 ≤ N ∧ N ≤ 1)
    (aux2 : let N := ∑ j : Fin 14, if (([0,1,2,3,4,6,8,9,12,16,17,18,20,24] : List ℕ).getD j.val 0).testBit 2 then (row.getD j.val 0 : ℤ) else 0; 2 ≤ N ∧ N ≤ 2)
    (aux3 : let N := ∑ j : Fin 14, if (([0,1,2,3,4,6,8,9,12,16,17,18,20,24] : List ℕ).getD j.val 0).testBit 3 then (row.getD j.val 0 : ℤ) else 0; 2 ≤ N ∧ N ≤ 2)
    (aux4 : let N := ∑ j : Fin 14, if (([0,1,2,3,4,6,8,9,12,16,17,18,20,24] : List ℕ).getD j.val 0).testBit 4 then (row.getD j.val 0 : ℤ) else 0; 1 ≤ N ∧ N ≤ 1)
    (c0 : row.getD 0 0 ≤ 3)
    (c1 : row.getD 1 0 ≤ 1)
    (c2 : row.getD 2 0 ≤ 1)
    (c3 : row.getD 3 0 ≤ 0)
    (c4 : row.getD 4 0 ≤ 1)
    (c5 : row.getD 5 0 ≤ 2)
    (c6 : row.getD 6 0 ≤ 1)
    (c7 : row.getD 7 0 ≤ 2)
    (c8 : row.getD 8 0 ≤ 2)
    (c9 : row.getD 9 0 ≤ 2)
    (c10 : row.getD 10 0 ≤ 0)
    (c11 : row.getD 11 0 ≤ 0)
    (c12 : row.getD 12 0 ≤ 1)
    (c13 : row.getD 13 0 ≤ 1)
    : row ∈ left := by
  let r := fun j : ℕ => row.getD j 0
  dsimp only at aux0 aux1 aux2 aux3 aux4
  have deg7 : r 0 + r 1 + r 2 + r 3 + r 4 + r 5 + r 6 + r 7 + r 8 + r 9 + r 10 + r 11 + r 12 + r 13 = 7 := by
    rw [Fin.sum_univ_def] at hd
    change (r 0 : ℤ) + ((r 1 : ℤ) + ((r 2 : ℤ) + ((r 3 : ℤ) + ((r 4 : ℤ) + ((r 5 : ℤ) + ((r 6 : ℤ) + ((r 7 : ℤ) + ((r 8 : ℤ) + ((r 9 : ℤ) + ((r 10 : ℤ) + ((r 11 : ℤ) + ((r 12 : ℤ) + ((r 13 : ℤ) + (0)))))))))))))) = 7 at hd
    omega
  have m0 : 0 ≤ r 1 + r 3 + r 7 + r 10 ∧ r 1 + r 3 + r 7 + r 10 ≤ 1 := by
    rw [Fin.sum_univ_def] at aux0
    change 0 ≤ 0 + ((r 1 : ℤ) + (0 + ((r 3 : ℤ) + (0 + (0 + (0 + ((r 7 : ℤ) + (0 + (0 + ((r 10 : ℤ) + (0 + (0 + (0 + (0)))))))))))))) ∧
      0 + ((r 1 : ℤ) + (0 + ((r 3 : ℤ) + (0 + (0 + (0 + ((r 7 : ℤ) + (0 + (0 + ((r 10 : ℤ) + (0 + (0 + (0 + (0)))))))))))))) ≤ 1 at aux0
    omega
  have m1 : 0 ≤ r 2 + r 3 + r 5 + r 11 ∧ r 2 + r 3 + r 5 + r 11 ≤ 1 := by
    rw [Fin.sum_univ_def] at aux1
    change 0 ≤ 0 + (0 + ((r 2 : ℤ) + ((r 3 : ℤ) + (0 + ((r 5 : ℤ) + (0 + (0 + (0 + (0 + (0 + ((r 11 : ℤ) + (0 + (0 + (0)))))))))))))) ∧
      0 + (0 + ((r 2 : ℤ) + ((r 3 : ℤ) + (0 + ((r 5 : ℤ) + (0 + (0 + (0 + (0 + (0 + ((r 11 : ℤ) + (0 + (0 + (0)))))))))))))) ≤ 1 at aux1
    omega
  have m2 : 2 ≤ r 4 + r 5 + r 8 + r 12 ∧ r 4 + r 5 + r 8 + r 12 ≤ 2 := by
    rw [Fin.sum_univ_def] at aux2
    change 2 ≤ 0 + (0 + (0 + (0 + ((r 4 : ℤ) + ((r 5 : ℤ) + (0 + (0 + ((r 8 : ℤ) + (0 + (0 + (0 + ((r 12 : ℤ) + (0 + (0)))))))))))))) ∧
      0 + (0 + (0 + (0 + ((r 4 : ℤ) + ((r 5 : ℤ) + (0 + (0 + ((r 8 : ℤ) + (0 + (0 + (0 + ((r 12 : ℤ) + (0 + (0)))))))))))))) ≤ 2 at aux2
    omega
  have m3 : 2 ≤ r 6 + r 7 + r 8 + r 13 ∧ r 6 + r 7 + r 8 + r 13 ≤ 2 := by
    rw [Fin.sum_univ_def] at aux3
    change 2 ≤ 0 + (0 + (0 + (0 + (0 + (0 + ((r 6 : ℤ) + ((r 7 : ℤ) + ((r 8 : ℤ) + (0 + (0 + (0 + (0 + ((r 13 : ℤ) + (0)))))))))))))) ∧
      0 + (0 + (0 + (0 + (0 + (0 + ((r 6 : ℤ) + ((r 7 : ℤ) + ((r 8 : ℤ) + (0 + (0 + (0 + (0 + ((r 13 : ℤ) + (0)))))))))))))) ≤ 2 at aux3
    omega
  have m4 : 1 ≤ r 9 + r 10 + r 11 + r 12 + r 13 ∧ r 9 + r 10 + r 11 + r 12 + r 13 ≤ 1 := by
    rw [Fin.sum_univ_def] at aux4
    change 1 ≤ 0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((r 9 : ℤ) + ((r 10 : ℤ) + ((r 11 : ℤ) + ((r 12 : ℤ) + ((r 13 : ℤ) + (0)))))))))))))) ∧
      0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((r 9 : ℤ) + ((r 10 : ℤ) + ((r 11 : ℤ) + ((r 12 : ℤ) + ((r 13 : ℤ) + (0)))))))))))))) ≤ 1 at aux4
    omega
  have e0 : r 0 = 7 - (r 1 + r 2 + r 3 + r 4 + r 5 + r 6 + r 7 + r 8 + r 9 + r 10 + r 11 + r 12 + r 13) := by omega
  have e4 : r 4 = 2 - (r 5 + r 8 + r 12) := by omega
  have e6 : r 6 = 2 - (r 7 + r 8 + r 13) := by omega
  have e9 : r 9 = 1 - (r 10 + r 11 + r 12 + r 13) := by omega
  have chk : leftTest (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10) (r 11) (r 12) (r 13) = true := by
    rw [e0,e4,e6,e9]
    have f0 := specialize_free leftOk c1
    have f1 := specialize_free f0 c2
    have f2 := specialize_free f1 c3
    have f3 := specialize_free f2 c5
    have f4 := specialize_free f3 c7
    have f5 := specialize_free f4 c8
    have f6 := specialize_free f5 c10
    have f7 := specialize_free f6 c11
    have f8 := specialize_free f7 c12
    have f9 := specialize_free f8 c13
    exact f9
  have eq : [r 0,r 1,r 2,r 3,r 4,r 5,r 6,r 7,r 8,r 9,r 10,r 11,r 12,r 13] = row := expand_row row 14 len
  change row ∈ left
  rw [← eq]
  unfold leftTest at chk
  exact accept_mem chk (decide_eq_true ⟨c0,c4,c6,c9,deg7,m0,m1,m2,m3,m4⟩)

private theorem leftCover (h : RealizedQuot q A a b) :
    highCounts (qm := q) b (rootCells q) (5 : Fin 20) ∈ left := by
  let row := highCounts (qm := q) b (rootCells q) (5 : Fin 20)
  let r := fun j : ℕ => row.getD j 0
  have len : row.length = 14 := by
    unfold row highCounts rowCountVec
    rw [List.length_map]
    rfl
  have c0 : r 0 ≤ 3 := rootCounts_capacity h (5 : Fin 20) (0 : Fin 14)
  have c1 : r 1 ≤ 1 := rootCounts_capacity h (5 : Fin 20) (1 : Fin 14)
  have c2 : r 2 ≤ 1 := rootCounts_capacity h (5 : Fin 20) (2 : Fin 14)
  have c3 : r 3 ≤ 0 := rootCounts_capacity h (5 : Fin 20) (3 : Fin 14)
  have c4 : r 4 ≤ 1 := rootCounts_capacity h (5 : Fin 20) (4 : Fin 14)
  have c5 : r 5 ≤ 2 := rootCounts_capacity h (5 : Fin 20) (5 : Fin 14)
  have c6 : r 6 ≤ 1 := rootCounts_capacity h (5 : Fin 20) (6 : Fin 14)
  have c7 : r 7 ≤ 2 := rootCounts_capacity h (5 : Fin 20) (7 : Fin 14)
  have c8 : r 8 ≤ 2 := rootCounts_capacity h (5 : Fin 20) (8 : Fin 14)
  have c9 : r 9 ≤ 2 := rootCounts_capacity h (5 : Fin 20) (9 : Fin 14)
  have c10 : r 10 ≤ 0 := by
    have z16 : A (b (5 : Fin 20)).1 (b 16).1 = 0 := (Five.missing 2 (5,16,19) (by decide) h)
    have he := highCounts_eq_sum h (rootCells q) (5 : Fin 20) (10 : Fin 14)
    erw [show bitmaskToFinset q.n ((rootCells q).getD 10 0) =
      {(16 : Fin 20)} by decide +kernel] at he
    erw [Finset.sum_singleton] at he
    change (r 10 : ℤ) = A (b (5 : Fin 20)).1 (b 16).1 at he
    rw [z16] at he
    omega
  have c11 : r 11 ≤ 0 := by
    have z17 : A (b (5 : Fin 20)).1 (b 17).1 = 0 := (Five.missing 2 (5,17,19) (by decide) h)
    have he := highCounts_eq_sum h (rootCells q) (5 : Fin 20) (11 : Fin 14)
    erw [show bitmaskToFinset q.n ((rootCells q).getD 11 0) =
      {(17 : Fin 20)} by decide +kernel] at he
    erw [Finset.sum_singleton] at he
    change (r 11 : ℤ) = A (b (5 : Fin 20)).1 (b 17).1 at he
    rw [z17] at he
    omega
  have c12 : r 12 ≤ 1 := rootCounts_capacity h (5 : Fin 20) (12 : Fin 14)
  have c13 : r 13 ≤ 1 := rootCounts_capacity h (5 : Fin 20) (13 : Fin 14)
  exact leftPure row len (counts_degree h h.partition (5 : Fin 20))
    (rootCounts_mixed_bounds h (5 : Fin 20) (0 : Fin 5))
    (rootCounts_mixed_bounds h (5 : Fin 20) (1 : Fin 5))
    (rootCounts_mixed_bounds h (5 : Fin 20) (2 : Fin 5))
    (rootCounts_mixed_bounds h (5 : Fin 20) (3 : Fin 5))
    (rootCounts_mixed_bounds h (5 : Fin 20) (4 : Fin 5))
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13

def right : List (List ℕ) := [
  [1,1,0,0,1,1,1,0,1,1,0,0,0,0],
  [1,1,1,0,1,0,0,0,2,1,0,0,0,0],
  [1,1,1,0,1,0,1,0,1,0,0,0,1,0],
  [2,0,0,0,1,1,0,1,1,1,0,0,0,0],
  [2,0,0,0,1,1,1,0,1,1,0,0,0,0],
  [2,0,0,0,1,1,1,1,0,0,0,0,1,0],
  [2,0,1,0,1,0,0,0,2,1,0,0,0,0],
  [2,0,1,0,1,0,0,1,1,0,0,0,1,0],
  [2,0,1,0,1,0,1,0,1,0,0,0,1,0],
  [2,1,0,0,0,1,0,0,2,1,0,0,0,0],
  [2,1,0,0,0,1,1,0,1,0,0,0,1,0],
  [2,1,0,0,1,0,0,0,2,1,0,0,0,0],
  [2,1,0,0,1,0,1,0,1,0,0,0,1,0],
  [2,1,0,0,1,1,0,0,1,0,0,0,0,1],
  [2,1,1,0,0,0,0,0,2,0,0,0,1,0],
  [3,0,0,0,0,1,0,0,2,1,0,0,0,0],
  [3,0,0,0,0,1,0,1,1,0,0,0,1,0],
  [3,0,0,0,0,1,1,0,1,0,0,0,1,0],
  [3,0,0,0,1,0,0,0,2,1,0,0,0,0],
  [3,0,0,0,1,0,0,1,1,0,0,0,1,0],
  [3,0,0,0,1,0,1,0,1,0,0,0,1,0],
  [3,0,0,0,1,1,0,0,1,0,0,0,0,1],
  [3,0,1,0,0,0,0,0,2,0,0,0,1,0],
  [3,1,0,0,0,0,0,0,2,0,0,0,1,0]]

private def rightTest (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : ℕ) : Bool :=
  accept right [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (decide (
    x0 ≤ 3 ∧
    x4 ≤ 1 ∧
    x6 ≤ 1 ∧
    x9 ≤ 2 ∧
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 = 7 ∧
    (0 ≤ x1 + x3 + x7 + x10 ∧ x1 + x3 + x7 + x10 ≤ 1) ∧
    (0 ≤ x2 + x3 + x5 + x11 ∧ x2 + x3 + x5 + x11 ≤ 1) ∧
    (3 ≤ x4 + x5 + x8 + x12 ∧ x4 + x5 + x8 + x12 ≤ 3) ∧
    (2 ≤ x6 + x7 + x8 + x13 ∧ x6 + x7 + x8 + x13 ≤ 2) ∧
    (1 ≤ x9 + x10 + x11 + x12 + x13 ∧ x9 + x10 + x11 + x12 + x13 ≤ 1)))

private theorem rightOk :
    (free 1 fun x1 =>
    (free 1 fun x2 =>
    (free 0 fun x3 =>
    (free 2 fun x5 =>
    (free 2 fun x7 =>
    (free 2 fun x8 =>
    (free 0 fun x10 =>
    (free 0 fun x11 =>
    (free 1 fun x12 =>
    (free 1 fun x13 =>
      rightTest (7 - (x1 + x2 + x3 + (3 - (x5 + x8 + x12)) + x5 + (2 - (x7 + x8 + x13)) + x7 + x8 + (1 - (x10 + x11 + x12 + x13)) + x10 + x11 + x12 + x13))
      x1 x2 x3 (3 - (x5 + x8 + x12)) x5 (2 - (x7 + x8 + x13)) x7 x8 (1 - (x10 + x11 + x12 + x13)) x10 x11 x12 x13)))))))))) = true := by decide +kernel

private theorem rightPure (row : List ℕ) (len : row.length = 14)
    (hd : (∑ j : Fin 14, (row.getD j.val 0 : ℤ)) = 7)
    (aux0 : let N := ∑ j : Fin 14, if (([0,1,2,3,4,6,8,9,12,16,17,18,20,24] : List ℕ).getD j.val 0).testBit 0 then (row.getD j.val 0 : ℤ) else 0; 0 ≤ N ∧ N ≤ 1)
    (aux1 : let N := ∑ j : Fin 14, if (([0,1,2,3,4,6,8,9,12,16,17,18,20,24] : List ℕ).getD j.val 0).testBit 1 then (row.getD j.val 0 : ℤ) else 0; 0 ≤ N ∧ N ≤ 1)
    (aux2 : let N := ∑ j : Fin 14, if (([0,1,2,3,4,6,8,9,12,16,17,18,20,24] : List ℕ).getD j.val 0).testBit 2 then (row.getD j.val 0 : ℤ) else 0; 3 ≤ N ∧ N ≤ 3)
    (aux3 : let N := ∑ j : Fin 14, if (([0,1,2,3,4,6,8,9,12,16,17,18,20,24] : List ℕ).getD j.val 0).testBit 3 then (row.getD j.val 0 : ℤ) else 0; 2 ≤ N ∧ N ≤ 2)
    (aux4 : let N := ∑ j : Fin 14, if (([0,1,2,3,4,6,8,9,12,16,17,18,20,24] : List ℕ).getD j.val 0).testBit 4 then (row.getD j.val 0 : ℤ) else 0; 1 ≤ N ∧ N ≤ 1)
    (c0 : row.getD 0 0 ≤ 3)
    (c1 : row.getD 1 0 ≤ 1)
    (c2 : row.getD 2 0 ≤ 1)
    (c3 : row.getD 3 0 ≤ 0)
    (c4 : row.getD 4 0 ≤ 1)
    (c5 : row.getD 5 0 ≤ 2)
    (c6 : row.getD 6 0 ≤ 1)
    (c7 : row.getD 7 0 ≤ 2)
    (c8 : row.getD 8 0 ≤ 2)
    (c9 : row.getD 9 0 ≤ 2)
    (c10 : row.getD 10 0 ≤ 0)
    (c11 : row.getD 11 0 ≤ 0)
    (c12 : row.getD 12 0 ≤ 1)
    (c13 : row.getD 13 0 ≤ 1)
    : row ∈ right := by
  let r := fun j : ℕ => row.getD j 0
  dsimp only at aux0 aux1 aux2 aux3 aux4
  have deg7 : r 0 + r 1 + r 2 + r 3 + r 4 + r 5 + r 6 + r 7 + r 8 + r 9 + r 10 + r 11 + r 12 + r 13 = 7 := by
    rw [Fin.sum_univ_def] at hd
    change (r 0 : ℤ) + ((r 1 : ℤ) + ((r 2 : ℤ) + ((r 3 : ℤ) + ((r 4 : ℤ) + ((r 5 : ℤ) + ((r 6 : ℤ) + ((r 7 : ℤ) + ((r 8 : ℤ) + ((r 9 : ℤ) + ((r 10 : ℤ) + ((r 11 : ℤ) + ((r 12 : ℤ) + ((r 13 : ℤ) + (0)))))))))))))) = 7 at hd
    omega
  have m0 : 0 ≤ r 1 + r 3 + r 7 + r 10 ∧ r 1 + r 3 + r 7 + r 10 ≤ 1 := by
    rw [Fin.sum_univ_def] at aux0
    change 0 ≤ 0 + ((r 1 : ℤ) + (0 + ((r 3 : ℤ) + (0 + (0 + (0 + ((r 7 : ℤ) + (0 + (0 + ((r 10 : ℤ) + (0 + (0 + (0 + (0)))))))))))))) ∧
      0 + ((r 1 : ℤ) + (0 + ((r 3 : ℤ) + (0 + (0 + (0 + ((r 7 : ℤ) + (0 + (0 + ((r 10 : ℤ) + (0 + (0 + (0 + (0)))))))))))))) ≤ 1 at aux0
    omega
  have m1 : 0 ≤ r 2 + r 3 + r 5 + r 11 ∧ r 2 + r 3 + r 5 + r 11 ≤ 1 := by
    rw [Fin.sum_univ_def] at aux1
    change 0 ≤ 0 + (0 + ((r 2 : ℤ) + ((r 3 : ℤ) + (0 + ((r 5 : ℤ) + (0 + (0 + (0 + (0 + (0 + ((r 11 : ℤ) + (0 + (0 + (0)))))))))))))) ∧
      0 + (0 + ((r 2 : ℤ) + ((r 3 : ℤ) + (0 + ((r 5 : ℤ) + (0 + (0 + (0 + (0 + (0 + ((r 11 : ℤ) + (0 + (0 + (0)))))))))))))) ≤ 1 at aux1
    omega
  have m2 : 3 ≤ r 4 + r 5 + r 8 + r 12 ∧ r 4 + r 5 + r 8 + r 12 ≤ 3 := by
    rw [Fin.sum_univ_def] at aux2
    change 3 ≤ 0 + (0 + (0 + (0 + ((r 4 : ℤ) + ((r 5 : ℤ) + (0 + (0 + ((r 8 : ℤ) + (0 + (0 + (0 + ((r 12 : ℤ) + (0 + (0)))))))))))))) ∧
      0 + (0 + (0 + (0 + ((r 4 : ℤ) + ((r 5 : ℤ) + (0 + (0 + ((r 8 : ℤ) + (0 + (0 + (0 + ((r 12 : ℤ) + (0 + (0)))))))))))))) ≤ 3 at aux2
    omega
  have m3 : 2 ≤ r 6 + r 7 + r 8 + r 13 ∧ r 6 + r 7 + r 8 + r 13 ≤ 2 := by
    rw [Fin.sum_univ_def] at aux3
    change 2 ≤ 0 + (0 + (0 + (0 + (0 + (0 + ((r 6 : ℤ) + ((r 7 : ℤ) + ((r 8 : ℤ) + (0 + (0 + (0 + (0 + ((r 13 : ℤ) + (0)))))))))))))) ∧
      0 + (0 + (0 + (0 + (0 + (0 + ((r 6 : ℤ) + ((r 7 : ℤ) + ((r 8 : ℤ) + (0 + (0 + (0 + (0 + ((r 13 : ℤ) + (0)))))))))))))) ≤ 2 at aux3
    omega
  have m4 : 1 ≤ r 9 + r 10 + r 11 + r 12 + r 13 ∧ r 9 + r 10 + r 11 + r 12 + r 13 ≤ 1 := by
    rw [Fin.sum_univ_def] at aux4
    change 1 ≤ 0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((r 9 : ℤ) + ((r 10 : ℤ) + ((r 11 : ℤ) + ((r 12 : ℤ) + ((r 13 : ℤ) + (0)))))))))))))) ∧
      0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((r 9 : ℤ) + ((r 10 : ℤ) + ((r 11 : ℤ) + ((r 12 : ℤ) + ((r 13 : ℤ) + (0)))))))))))))) ≤ 1 at aux4
    omega
  have e0 : r 0 = 7 - (r 1 + r 2 + r 3 + r 4 + r 5 + r 6 + r 7 + r 8 + r 9 + r 10 + r 11 + r 12 + r 13) := by omega
  have e4 : r 4 = 3 - (r 5 + r 8 + r 12) := by omega
  have e6 : r 6 = 2 - (r 7 + r 8 + r 13) := by omega
  have e9 : r 9 = 1 - (r 10 + r 11 + r 12 + r 13) := by omega
  have chk : rightTest (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10) (r 11) (r 12) (r 13) = true := by
    rw [e0,e4,e6,e9]
    have f0 := specialize_free rightOk c1
    have f1 := specialize_free f0 c2
    have f2 := specialize_free f1 c3
    have f3 := specialize_free f2 c5
    have f4 := specialize_free f3 c7
    have f5 := specialize_free f4 c8
    have f6 := specialize_free f5 c10
    have f7 := specialize_free f6 c11
    have f8 := specialize_free f7 c12
    have f9 := specialize_free f8 c13
    exact f9
  have eq : [r 0,r 1,r 2,r 3,r 4,r 5,r 6,r 7,r 8,r 9,r 10,r 11,r 12,r 13] = row := expand_row row 14 len
  change row ∈ right
  rw [← eq]
  unfold rightTest at chk
  exact accept_mem chk (decide_eq_true ⟨c0,c4,c6,c9,deg7,m0,m1,m2,m3,m4⟩)

private theorem rightCover (h : RealizedQuot q A a b) :
    highCounts (qm := q) b (rootCells q) (16 : Fin 20) ∈ right := by
  let row := highCounts (qm := q) b (rootCells q) (16 : Fin 20)
  let r := fun j : ℕ => row.getD j 0
  have len : row.length = 14 := by
    unfold row highCounts rowCountVec
    rw [List.length_map]
    rfl
  have c0 : r 0 ≤ 3 := rootCounts_capacity h (16 : Fin 20) (0 : Fin 14)
  have c1 : r 1 ≤ 1 := rootCounts_capacity h (16 : Fin 20) (1 : Fin 14)
  have c2 : r 2 ≤ 1 := rootCounts_capacity h (16 : Fin 20) (2 : Fin 14)
  have c3 : r 3 ≤ 0 := by
    have z5 : A (b (16 : Fin 20)).1 (b 5).1 = 0 := (h.hA.symm _ _).trans (Five.missing 2 (5,16,19) (by decide) h)
    have he := highCounts_eq_sum h (rootCells q) (16 : Fin 20) (3 : Fin 14)
    erw [show bitmaskToFinset q.n ((rootCells q).getD 3 0) =
      {(5 : Fin 20)} by decide +kernel] at he
    erw [Finset.sum_singleton] at he
    change (r 3 : ℤ) = A (b (16 : Fin 20)).1 (b 5).1 at he
    rw [z5] at he
    omega
  have c4 : r 4 ≤ 1 := rootCounts_capacity h (16 : Fin 20) (4 : Fin 14)
  have c5 : r 5 ≤ 2 := rootCounts_capacity h (16 : Fin 20) (5 : Fin 14)
  have c6 : r 6 ≤ 1 := rootCounts_capacity h (16 : Fin 20) (6 : Fin 14)
  have c7 : r 7 ≤ 2 := rootCounts_capacity h (16 : Fin 20) (7 : Fin 14)
  have c8 : r 8 ≤ 2 := rootCounts_capacity h (16 : Fin 20) (8 : Fin 14)
  have c9 : r 9 ≤ 2 := rootCounts_capacity h (16 : Fin 20) (9 : Fin 14)
  have c10 : r 10 ≤ 0 := rootCounts_capacity h (16 : Fin 20) (10 : Fin 14)
  have c11 : r 11 ≤ 0 := by
    have z17 : A (b (16 : Fin 20)).1 (b 17).1 = 0 := (Five.missing 2 (16,17,19) (by decide) h)
    have he := highCounts_eq_sum h (rootCells q) (16 : Fin 20) (11 : Fin 14)
    erw [show bitmaskToFinset q.n ((rootCells q).getD 11 0) =
      {(17 : Fin 20)} by decide +kernel] at he
    erw [Finset.sum_singleton] at he
    change (r 11 : ℤ) = A (b (16 : Fin 20)).1 (b 17).1 at he
    rw [z17] at he
    omega
  have c12 : r 12 ≤ 1 := rootCounts_capacity h (16 : Fin 20) (12 : Fin 14)
  have c13 : r 13 ≤ 1 := rootCounts_capacity h (16 : Fin 20) (13 : Fin 14)
  exact rightPure row len (counts_degree h h.partition (16 : Fin 20))
    (rootCounts_mixed_bounds h (16 : Fin 20) (0 : Fin 5))
    (rootCounts_mixed_bounds h (16 : Fin 20) (1 : Fin 5))
    (rootCounts_mixed_bounds h (16 : Fin 20) (2 : Fin 5))
    (rootCounts_mixed_bounds h (16 : Fin 20) (3 : Fin 5))
    (rootCounts_mixed_bounds h (16 : Fin 20) (4 : Fin 5))
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13

theorem cover (h : RealizedQuot Five.designs[27].model A a b) :
    highCounts (qm := Five.designs[27].model) b (rootCells Five.designs[27].model) (5 : Fin 20) ∈ left ∧
    highCounts (qm := Five.designs[27].model) b (rootCells Five.designs[27].model) (16 : Fin 20) ∈ right :=
  ⟨leftCover h, rightCover h⟩

#print axioms cover
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Duo.P21
