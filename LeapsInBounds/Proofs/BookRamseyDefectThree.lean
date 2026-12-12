module

public import LeapsInBounds.Proofs.BookRamseyDefectSpectra

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

structure ThreeCase where
  family : ℕ
  idx : ℕ
  K : List ℕ
  M : List ℕ
  counts : List ℤ

def ThreeCase.model (c : ThreeCase) : QModel := ⟨3, c.family, c.K, c.M⟩

def threeCases : List ThreeCase := [
  ⟨0,0,[6,1,1],[0,0,0,0,0,0,0,1,1,2,2,2,2,3,3,4,4,4,4,5,5,6],[7,2,4,2,4,2,1,0]⟩,
  ⟨0,1,[6,1,1],[0,0,0,0,0,0,1,1,1,2,2,2,2,2,3,4,4,4,4,4,5,7],[6,3,5,1,5,1,0,1]⟩,
  ⟨1,0,[6,5,3],[0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,4,4,4,4,4,4],[4,6,6,0,6,0,0,0]⟩,
  ⟨1,1,[6,5,3],[0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,4,4,4,4,4,4],[5,5,5,1,6,0,0,0]⟩,
  ⟨1,2,[6,5,3],[0,0,0,0,0,0,1,1,1,1,2,2,2,2,2,3,4,4,4,4,4,5],[6,4,5,1,5,1,0,0]⟩,
  ⟨1,3,[6,5,3],[0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,4,4,4,4,5,6],[7,4,4,1,4,1,1,0]⟩,
  ⟨1,4,[6,5,3],[0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,4,4,4,4,4,7],[6,5,5,0,5,0,0,1]⟩]

def lowThree (e : ℤ) (i j : Fin 3) : ℤ :=
  if i = j then 0 else if i = 0 ∨ j = 0 then 1 else e

def ThreeCase.wellFormed (c : ThreeCase) : Prop :=
  c.K.length = 3 ∧ c.M.length = 22 ∧
  (∀ i j : Fin 3, lowThree (c.family : ℤ) i j = if (c.K.getD i.val 0).testBit j.val then 1 else 0) ∧
  (∀ v : Fin 22, c.M.getD v.val 0 < 8) ∧
  (∀ t : Fin 8, c.model.frequency t.val = c.counts.getD t.val 0) ∧
  c.M.Pairwise (· ≤ ·)

instance (c : ThreeCase) : Decidable c.wellFormed := by
  unfold ThreeCase.wellFormed
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem threeCases_checked : threeCases.all (fun c => decide c.wellFormed) = true := by
  decide +kernel

def hist8 (n : ℕ → ℤ) := [n 0,n 1,n 2,n 3,n 4,n 5,n 6,n 7]

set_option maxHeartbeats 500000 in
theorem classify_counts (e x y z : ℤ) (n : ℕ → ℤ)
    (he : e = 0 ∨ e = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : x ≤ y) (hyz : y ≤ z)
    (hr : y + z ≤ 2*e)
    (hn : 0 ≤ n 7)
    (h0 : n 0 + n 1 + n 2 + n 3 + n 4 + n 5 + n 6 + n 7 = 22)
    (h1 : n 1 + n 3 + n 5 + n 7 = 6)
    (h2 : n 2 + n 3 + n 6 + n 7 = 7-e)
    (h3 : n 4 + n 5 + n 6 + n 7 = 7-e)
    (h4 : x = 2-e-(n 3 + n 7)) (h5 : y = 2-e-(n 5 + n 7))
    (h6 : z = 1-(n 6 + n 7)) (hn6 : 0 ≤ n 6) :
    ∃ c ∈ threeCases, (c.family : ℤ) = e ∧ c.counts = hist8 n := by
  let vec := fun (E X Y Z T : ℤ) =>
    let a := 2 - E - X - T
    let b := 2 - E - Y - T
    let c := 1 - Z - T
    let p := 6 - a - b - T
    let r := 7 - E - a - c - T
    let u := 7 - E - b - c - T
    [22 - p - r - a - u - b - c - T, p, r, a, u, b, c, T]
  have hv : hist8 n = vec e x y z (n 7) := by
    simp only [hist8, vec, List.cons.injEq, and_true]
    omega
  rw [hv]
  have hh :
      (e = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ n 7 = 0) ∨
      (e = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ n 7 = 1) ∨
      (e = 1 ∧ x = 1 ∧ y = 1 ∧ z = 1 ∧ n 7 = 0) ∨
      (e = 1 ∧ x = 0 ∧ y = 1 ∧ z = 1 ∧ n 7 = 0) ∨
      (e = 1 ∧ x = 0 ∧ y = 0 ∧ z = 1 ∧ n 7 = 0) ∨
      (e = 1 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ n 7 = 0) ∨
      (e = 1 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ n 7 = 1) := by
    rcases he with he | he
    · rcases le_or_gt (n 7) 0 with ht|ht
      · left; omega
      · right; left; omega
    · right; right
      by_cases h : 0 < x
      · left; omega
      right
      by_cases h' : 0 < y
      · left; omega
      right
      by_cases h'' : 0 < z
      · left; omega
      right
      by_cases ht : 0 < n 7
      · right; omega
      left; omega
  rcases hh with ⟨heq,hx',hy',hz',ht⟩ | ⟨heq,hx',hy',hz',ht⟩ | ⟨heq,hx',hy',hz',ht⟩ | ⟨heq,hx',hy',hz',ht⟩ | ⟨heq,hx',hy',hz',ht⟩ | ⟨heq,hx',hy',hz',ht⟩ | ⟨heq,hx',hy',hz',ht⟩
  · refine ⟨threeCases[0], List.getElem_mem (by decide), heq.symm, ?_⟩
    rw [heq,hx',hy',hz',ht]
    rfl
  · refine ⟨threeCases[1], List.getElem_mem (by decide), heq.symm, ?_⟩
    rw [heq,hx',hy',hz',ht]
    rfl
  · refine ⟨threeCases[2], List.getElem_mem (by decide), heq.symm, ?_⟩
    rw [heq,hx',hy',hz',ht]
    rfl
  · refine ⟨threeCases[3], List.getElem_mem (by decide), heq.symm, ?_⟩
    rw [heq,hx',hy',hz',ht]
    rfl
  · refine ⟨threeCases[4], List.getElem_mem (by decide), heq.symm, ?_⟩
    rw [heq,hx',hy',hz',ht]
    rfl
  · refine ⟨threeCases[5], List.getElem_mem (by decide), heq.symm, ?_⟩
    rw [heq,hx',hy',hz',ht]
    rfl
  · refine ⟨threeCases[6], List.getElem_mem (by decide), heq.symm, ?_⟩
    rw [heq,hx',hy',hz',ht]
    rfl

variable {A : Fin 25 → Fin 25 → ℤ}

def lowRank (A : Fin 25 → Fin 25 → ℤ) (u : Fin 25) : ℤ :=
  (∑ j ∈ lowVertices A, deficit 2 9 A u j) - 3 * ∑ j ∈ lowVertices A, A u j

theorem ordered_low (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (a : Fin 3 ≃ {u // u ∈ lowVertices A})
    (hs : Monotone (fun i => lowRank A (a i).1)) :
    A (a 0).1 (a 1).1 = 1 ∧ A (a 0).1 (a 2).1 = 1 ∧
    deficit 2 9 A (a 0).1 (a 1).1 ≤ deficit 2 9 A (a 0).1 (a 2).1 ∧
    deficit 2 9 A (a 0).1 (a 2).1 ≤ deficit 2 9 A (a 1).1 (a 2).1 ∧
    deficit 2 9 A (a 0).1 (a 2).1 + deficit 2 9 A (a 1).1 (a 2).1 ≤
      2 * A (a 1).1 (a 2).1 := by
  have h01 := hs (show (0 : Fin 3) ≤ 1 by decide)
  have h12 := hs (show (1 : Fin 3) ≤ 2 by decide)
  simp only [lowRank, sum_over_L a] at h01 h12
  have r0 := low_budget h d a 0
  have r1 := low_budget h d a 1
  have r2 := low_budget h d a 2
  simp only [Fin.sum_univ_three] at h01 h12 r0 r1 r2
  have hx := deficit_nonnegative h (a 0).1 (a 1).1
  have hy := deficit_nonnegative h (a 0).1 (a 2).1
  have hz := deficit_nonnegative h (a 1).1 (a 2).1
  have he := h.binary (a 0).1 (a 1).1
  have hf := h.binary (a 0).1 (a 2).1
  have hg := h.binary (a 1).1 (a 2).1
  simp only [ h.loopless, deficit_diag h, h.symm (a 1).1 (a 0).1,
    h.symm (a 2).1 (a 0).1, h.symm (a 2).1 (a 1).1, deficit_symm h (a 1).1 (a 0).1,
    deficit_symm h (a 2).1 (a 0).1, deficit_symm h (a 2).1 (a 1).1] at h01 h12 r0 r1 r2
  omega

theorem value_hist8 (n : ℕ → ℤ) (t : Fin 8) :
    (hist8 n).getD t.val 0 = n t.val := by
  fin_cases t <;> rfl


end LeapsInBounds.Proofs.BookRamseyDefectQuotient
