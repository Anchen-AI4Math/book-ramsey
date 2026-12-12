module

public import LeapsInBounds.Proofs.BookRamseyDefectFive

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

abbrev Hist := ℕ → ℤ

/-- Five low degree equations, ten pair deficits, and their row budgets. -/
def Linear (n : Hist) (u0 u1 u2 u3 u4 c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 s0 s1 s2 s3 s4 : ℤ) : Prop :=
  ∃ y01 y02 y03 y04 y12 y13 y14 y23 y24 y34 : ℤ,
  0 ≤ y01 ∧
  0 ≤ y02 ∧
  0 ≤ y03 ∧
  0 ≤ y04 ∧
  0 ≤ y12 ∧
  0 ≤ y13 ∧
  0 ≤ y14 ∧
  0 ≤ y23 ∧
  0 ≤ y24 ∧
  0 ≤ y34 ∧
  y01 + y02 + y03 + y04 ≤ s0 ∧
  y01 + y12 + y13 + y14 ≤ s1 ∧
  y02 + y12 + y23 + y24 ≤ s2 ∧
  y03 + y13 + y23 + y34 ≤ s3 ∧
  y04 + y14 + y24 + y34 ≤ s4 ∧
  n 0 + n 1 + n 2 + n 3 + n 4 + n 5 + n 6 + n 7 + n 8 + n 9 + n 10 + n 11 + n 12 + n 13 + n 14 + n 15 + n 16 + n 17 + n 18 + n 19 + n 20 + n 21 + n 22 + n 23 + n 24 + n 25 + n 26 + n 27 + n 28 + n 29 + n 30 + n 31 = 20 ∧
  n 1 + n 3 + n 5 + n 7 + n 9 + n 11 + n 13 + n 15 + n 17 + n 19 + n 21 + n 23 + n 25 + n 27 + n 29 + n 31 = u0 ∧
  n 2 + n 3 + n 6 + n 7 + n 10 + n 11 + n 14 + n 15 + n 18 + n 19 + n 22 + n 23 + n 26 + n 27 + n 30 + n 31 = u1 ∧
  n 4 + n 5 + n 6 + n 7 + n 12 + n 13 + n 14 + n 15 + n 20 + n 21 + n 22 + n 23 + n 28 + n 29 + n 30 + n 31 = u2 ∧
  n 8 + n 9 + n 10 + n 11 + n 12 + n 13 + n 14 + n 15 + n 24 + n 25 + n 26 + n 27 + n 28 + n 29 + n 30 + n 31 = u3 ∧
  n 16 + n 17 + n 18 + n 19 + n 20 + n 21 + n 22 + n 23 + n 24 + n 25 + n 26 + n 27 + n 28 + n 29 + n 30 + n 31 = u4 ∧
  y01 = c01 - (n 3 + n 7 + n 11 + n 15 + n 19 + n 23 + n 27 + n 31) ∧
  y02 = c02 - (n 5 + n 7 + n 13 + n 15 + n 21 + n 23 + n 29 + n 31) ∧
  y03 = c03 - (n 9 + n 11 + n 13 + n 15 + n 25 + n 27 + n 29 + n 31) ∧
  y04 = c04 - (n 17 + n 19 + n 21 + n 23 + n 25 + n 27 + n 29 + n 31) ∧
  y12 = c12 - (n 6 + n 7 + n 14 + n 15 + n 22 + n 23 + n 30 + n 31) ∧
  y13 = c13 - (n 10 + n 11 + n 14 + n 15 + n 26 + n 27 + n 30 + n 31) ∧
  y14 = c14 - (n 18 + n 19 + n 22 + n 23 + n 26 + n 27 + n 30 + n 31) ∧
  y23 = c23 - (n 12 + n 13 + n 14 + n 15 + n 28 + n 29 + n 30 + n 31) ∧
  y24 = c24 - (n 20 + n 21 + n 22 + n 23 + n 28 + n 29 + n 30 + n 31) ∧
  y34 = c34 - (n 24 + n 25 + n 26 + n 27 + n 28 + n 29 + n 30 + n 31)

def deg5 (K : List ℕ) (i : Fin 5) := ∑ k, entry K i k
def co5 (K : List ℕ) (i j : Fin 5) := ∑ k, entry K i k * entry K j k

def Constraints (K : List ℕ) (n : Hist) : Prop :=
  Linear n (8 - deg5 K 0) (8 - deg5 K 1) (8 - deg5 K 2) (8 - deg5 K 3) (8 - deg5 K 4)
    (2 - co5 K 0 1) (2 - co5 K 0 2) (2 - co5 K 0 3) (2 - co5 K 0 4) (2 - co5 K 1 2) (2 - co5 K 1 3) (2 - co5 K 1 4) (2 - co5 K 2 3) (2 - co5 K 2 4) (2 - co5 K 3 4)
    (1 - 5 + 2 * deg5 K 0) (1 - 5 + 2 * deg5 K 1) (1 - 5 + 2 * deg5 K 2) (1 - 5 + 2 * deg5 K 3) (1 - 5 + 2 * deg5 K 4)

set_option maxHeartbeats 2000000 in
theorem constraints {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (a : Fin 5 ≃ {u // u ∈ lowVertices A}) (K : List ℕ)
    (hk : ∀ i j, A (a i).1 (a j).1 = entry K i j) : Constraints K (spectrum a) := by
  let n := spectrum a
  let y := fun i j : Fin 5 => deficit 2 9 A (a i).1 (a j).1
  refine ⟨y 0 1,y 0 2,y 0 3,y 0 4,y 1 2,y 1 3,y 1 4,y 2 3,y 2 4,y 3 4,
    deficit_nonnegative h _ _,deficit_nonnegative h _ _,deficit_nonnegative h _ _,deficit_nonnegative h _ _,deficit_nonnegative h _ _,deficit_nonnegative h _ _,deficit_nonnegative h _ _,deficit_nonnegative h _ _,deficit_nonnegative h _ _,deficit_nonnegative h _ _,
    ?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have hw := low_budget h d a 0
    simp_rw [hk] at hw
    rw [show (∑ j, deficit 2 9 A (a 0).1 (a j).1) = y 0 0 + y 0 1 + y 0 2 + y 0 3 + y 0 4 by
      simp [y, Fin.sum_univ_succ, add_assoc]] at hw
    have hy : y 0 0 = 0 := deficit_diag h _
    unfold deg5; omega
  · have hw := low_budget h d a 1
    simp_rw [hk] at hw
    rw [show (∑ j, deficit 2 9 A (a 1).1 (a j).1) = y 1 0 + y 1 1 + y 1 2 + y 1 3 + y 1 4 by
      simp [y, Fin.sum_univ_succ, add_assoc]] at hw
    have hy : y 1 1 = 0 := deficit_diag h _
    have hs0 : y 1 0 = y 0 1 := deficit_symm h _ _
    unfold deg5; omega
  · have hw := low_budget h d a 2
    simp_rw [hk] at hw
    rw [show (∑ j, deficit 2 9 A (a 2).1 (a j).1) = y 2 0 + y 2 1 + y 2 2 + y 2 3 + y 2 4 by
      simp [y, Fin.sum_univ_succ, add_assoc]] at hw
    have hy : y 2 2 = 0 := deficit_diag h _
    have hs0 : y 2 0 = y 0 2 := deficit_symm h _ _
    have hs1 : y 2 1 = y 1 2 := deficit_symm h _ _
    unfold deg5; omega
  · have hw := low_budget h d a 3
    simp_rw [hk] at hw
    rw [show (∑ j, deficit 2 9 A (a 3).1 (a j).1) = y 3 0 + y 3 1 + y 3 2 + y 3 3 + y 3 4 by
      simp [y, Fin.sum_univ_succ, add_assoc]] at hw
    have hy : y 3 3 = 0 := deficit_diag h _
    have hs0 : y 3 0 = y 0 3 := deficit_symm h _ _
    have hs1 : y 3 1 = y 1 3 := deficit_symm h _ _
    have hs2 : y 3 2 = y 2 3 := deficit_symm h _ _
    unfold deg5; omega
  · have hw := low_budget h d a 4
    simp_rw [hk] at hw
    rw [show (∑ j, deficit 2 9 A (a 4).1 (a j).1) = y 4 0 + y 4 1 + y 4 2 + y 4 3 + y 4 4 by
      simp [y, Fin.sum_univ_succ, add_assoc]] at hw
    have hy : y 4 4 = 0 := deficit_diag h _
    have hs0 : y 4 0 = y 0 4 := deficit_symm h _ _
    have hs1 : y 4 1 = y 1 4 := deficit_symm h _ _
    have hs2 : y 4 2 = y 2 4 := deficit_symm h _ _
    have hs3 : y 4 3 = y 3 4 := deficit_symm h _ _
    unfold deg5; omega
  · have hw := spectrum_total a
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change n 0 + n 1 + n 2 + n 3 + n 4 + n 5 + n 6 + n 7 + n 8 + n 9 + n 10 + n 11 + n 12 + n 13 + n 14 + n 15 + n 16 + n 17 + n 18 + n 19 + n 20 + n 21 + n 22 + n 23 + n 24 + n 25 + n 26 + n 27 + n 28 + n 29 + n 30 + n 31 = 20 at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_degree h a 0
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change 0 + n 1 + 0 + n 3 + 0 + n 5 + 0 + n 7 + 0 + n 9 + 0 + n 11 + 0 + n 13 + 0 + n 15 + 0 + n 17 + 0 + n 19 + 0 + n 21 + 0 + n 23 + 0 + n 25 + 0 + n 27 + 0 + n 29 + 0 + n 31 = 8 - deg5 K 0 at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_degree h a 1
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change 0 + 0 + n 2 + n 3 + 0 + 0 + n 6 + n 7 + 0 + 0 + n 10 + n 11 + 0 + 0 + n 14 + n 15 + 0 + 0 + n 18 + n 19 + 0 + 0 + n 22 + n 23 + 0 + 0 + n 26 + n 27 + 0 + 0 + n 30 + n 31 = 8 - deg5 K 1 at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_degree h a 2
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change 0 + 0 + 0 + 0 + n 4 + n 5 + n 6 + n 7 + 0 + 0 + 0 + 0 + n 12 + n 13 + n 14 + n 15 + 0 + 0 + 0 + 0 + n 20 + n 21 + n 22 + n 23 + 0 + 0 + 0 + 0 + n 28 + n 29 + n 30 + n 31 = 8 - deg5 K 2 at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_degree h a 3
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + n 8 + n 9 + n 10 + n 11 + n 12 + n 13 + n 14 + n 15 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + n 24 + n 25 + n 26 + n 27 + n 28 + n 29 + n 30 + n 31 = 8 - deg5 K 3 at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_degree h a 4
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + n 16 + n 17 + n 18 + n 19 + n 20 + n 21 + n 22 + n 23 + n 24 + n 25 + n 26 + n 27 + n 28 + n 29 + n 30 + n 31 = 8 - deg5 K 4 at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_pair h a 0 1 (by decide)
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change y 0 1 = 2 - co5 K 0 1 - (0 + 0 + 0 + n 3 + 0 + 0 + 0 + n 7 + 0 + 0 + 0 + n 11 + 0 + 0 + 0 + n 15 + 0 + 0 + 0 + n 19 + 0 + 0 + 0 + n 23 + 0 + 0 + 0 + n 27 + 0 + 0 + 0 + n 31) at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_pair h a 0 2 (by decide)
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change y 0 2 = 2 - co5 K 0 2 - (0 + 0 + 0 + 0 + 0 + n 5 + 0 + n 7 + 0 + 0 + 0 + 0 + 0 + n 13 + 0 + n 15 + 0 + 0 + 0 + 0 + 0 + n 21 + 0 + n 23 + 0 + 0 + 0 + 0 + 0 + n 29 + 0 + n 31) at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_pair h a 0 3 (by decide)
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change y 0 3 = 2 - co5 K 0 3 - (0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + n 9 + 0 + n 11 + 0 + n 13 + 0 + n 15 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + n 25 + 0 + n 27 + 0 + n 29 + 0 + n 31) at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_pair h a 0 4 (by decide)
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change y 0 4 = 2 - co5 K 0 4 - (0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + n 17 + 0 + n 19 + 0 + n 21 + 0 + n 23 + 0 + n 25 + 0 + n 27 + 0 + n 29 + 0 + n 31) at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_pair h a 1 2 (by decide)
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change y 1 2 = 2 - co5 K 1 2 - (0 + 0 + 0 + 0 + 0 + 0 + n 6 + n 7 + 0 + 0 + 0 + 0 + 0 + 0 + n 14 + n 15 + 0 + 0 + 0 + 0 + 0 + 0 + n 22 + n 23 + 0 + 0 + 0 + 0 + 0 + 0 + n 30 + n 31) at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_pair h a 1 3 (by decide)
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change y 1 3 = 2 - co5 K 1 3 - (0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + n 10 + n 11 + 0 + 0 + n 14 + n 15 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + n 26 + n 27 + 0 + 0 + n 30 + n 31) at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_pair h a 1 4 (by decide)
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change y 1 4 = 2 - co5 K 1 4 - (0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + n 18 + n 19 + 0 + 0 + n 22 + n 23 + 0 + 0 + n 26 + n 27 + 0 + 0 + n 30 + n 31) at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_pair h a 2 3 (by decide)
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change y 2 3 = 2 - co5 K 2 3 - (0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + n 12 + n 13 + n 14 + n 15 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + n 28 + n 29 + n 30 + n 31) at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_pair h a 2 4 (by decide)
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change y 2 4 = 2 - co5 K 2 4 - (0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + n 20 + n 21 + n 22 + n 23 + 0 + 0 + 0 + 0 + n 28 + n 29 + n 30 + n 31) at hw
    simpa only [add_zero, zero_add] using hw
  · have hw := spectrum_pair h a 3 4 (by decide)
    simp_rw [hk] at hw
    simp only [spectrumSum, show (2 : ℕ)^5 = 32 by decide, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at hw
    change y 3 4 = 2 - co5 K 3 4 - (0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + n 24 + n 25 + n 26 + n 27 + n 28 + n 29 + n 30 + n 31) at hw
    simpa only [add_zero, zero_add] using hw

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five
