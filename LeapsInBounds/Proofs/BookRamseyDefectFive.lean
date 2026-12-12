module

public import LeapsInBounds.Proofs.BookRamseyDefectSpectra

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

abbrev Mat := Fin 5 → Fin 5 → ℤ

def low : List (List ℕ) :=
  [[30,17,9,5,3], [24,20,10,5,3], [26,21,10,5,3], [30,21,11,5,3]]

def entry (K : List ℕ) (i j : Fin 5) : ℤ :=
  if (K.getD i.val 0).testBit j.val then 1 else 0

private def bit (b : Bool) : ℤ := if b then 1 else 0

private def matrix (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool) : Mat :=
  ![![0, bit b01, bit b02, bit b03, bit b04],
    ![bit b01, 0, bit b12, bit b13, bit b14],
    ![bit b02, bit b12, 0, bit b23, bit b24],
    ![bit b03, bit b13, bit b23, 0, bit b34],
    ![bit b04, bit b14, bit b24, bit b34, 0]]

private def add5 (v : Fin 5 → ℤ) := v 0 + v 1 + v 2 + v 3 + v 4
private def row (f : Mat) (i : Fin 5) := add5 (f i)

private def good (f : Mat) : Prop :=
  2 ≤ row f 0 ∧ row f 0 ≤ row f 1 ∧ row f 1 ≤ row f 2 ∧
  row f 2 ≤ row f 3 ∧ row f 3 ≤ row f 4 ∧
  ∀ i j : Fin 5, i ≠ j → add5 (fun k => f i k * f j k) ≤ 2

private instance (f : Mat) : Decidable (good f) := by unfold good; infer_instance

structure Plan where
  g : Fin 4
  p : Fin 5 → Fin 5
  q : Fin 5 → Fin 5

private def plans : List Plan := [
  ⟨0, ![4,0,1,2,3], ![1,2,3,4,0]⟩,
  ⟨1, ![0,1,2,3,4], ![0,1,2,3,4]⟩,
  ⟨2, ![3,4,1,2,0], ![4,2,3,0,1]⟩,
  ⟨3, ![4,2,3,0,1], ![3,4,1,2,0]⟩,
  ⟨1, ![0,1,2,4,3], ![0,1,2,4,3]⟩,
  ⟨2, ![3,4,2,1,0], ![4,3,2,0,1]⟩,
  ⟨0, ![4,0,1,3,2], ![1,2,4,3,0]⟩,
  ⟨1, ![0,1,3,2,4], ![0,1,3,2,4]⟩,
  ⟨2, ![3,4,0,2,1], ![2,4,3,0,1]⟩,
  ⟨3, ![4,2,3,1,0], ![4,3,1,2,0]⟩,
  ⟨1, ![0,1,3,4,2], ![0,1,4,2,3]⟩,
  ⟨1, ![0,1,4,2,3], ![0,1,3,4,2]⟩,
  ⟨2, ![3,4,2,0,1], ![3,4,2,0,1]⟩,
  ⟨1, ![0,1,4,3,2], ![0,1,4,3,2]⟩,
  ⟨0, ![4,0,2,3,1], ![1,4,2,3,0]⟩,
  ⟨1, ![0,2,3,1,4], ![0,3,1,2,4]⟩,
  ⟨2, ![3,4,0,1,2], ![2,3,4,0,1]⟩,
  ⟨1, ![0,2,3,4,1], ![0,4,1,2,3]⟩,
  ⟨1, ![0,2,4,1,3], ![0,3,1,4,2]⟩,
  ⟨2, ![3,4,1,0,2], ![3,2,4,0,1]⟩,
  ⟨1, ![0,2,4,3,1], ![0,4,1,3,2]⟩,
  ⟨1, ![0,3,4,1,2], ![0,3,4,1,2]⟩,
  ⟨1, ![0,3,4,2,1], ![0,4,3,1,2]⟩]

private def hit (f : Mat) (x : Plan) : Bool :=
  decide (∀ i j, f (x.p i) (x.p j) = entry (low[x.g.val]'(x.g.isLt)) i j)

private theorem inverse_checked : plans.all (fun x =>
    decide (∀ i, x.p (x.q i) = i ∧ x.q (x.p i) = i)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem classified : ∀ b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool,
    let f := matrix b01 b02 b03 b04 b12 b13 b14 b23 b24 b34
    good f → plans.any (hit f) = true := by decide +kernel

private theorem add5_eq (v : Fin 5 → ℤ) : add5 v = ∑ k, v k := by
  simp [add5, Fin.sum_univ_succ, add_assoc]

variable {A : Fin 25 → Fin 25 → ℤ}

private theorem matrix_of (h : Avoiding 2 9 A) (a : Fin 5 ≃ {u // u ∈ lowVertices A}) :
    ∃ b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool,
    (fun i j => A (a i).1 (a j).1) = matrix b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 := by
  have hb (u v : Fin 25) : A u v = bit (decide (A u v = 1)) := by
    rcases h.binary u v with hv|hv <;> simp [bit, hv]
  refine ⟨decide (A (a 0).1 (a 1).1 = 1),
    decide (A (a 0).1 (a 2).1 = 1),
    decide (A (a 0).1 (a 3).1 = 1),
    decide (A (a 0).1 (a 4).1 = 1),
    decide (A (a 1).1 (a 2).1 = 1),
    decide (A (a 1).1 (a 3).1 = 1),
    decide (A (a 1).1 (a 4).1 = 1),
    decide (A (a 2).1 (a 3).1 = 1),
    decide (A (a 2).1 (a 4).1 = 1),
    decide (A (a 3).1 (a 4).1 = 1), ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> first | exact h.loopless _ | exact hb _ _ |
    exact (h.symm _ _).trans (hb _ _)

theorem low_cover (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 110) :
    ∃ K ∈ low, ∃ a : Fin 5 ≃ {u // u ∈ lowVertices A},
      ∀ i j, A (a i).1 (a j).1 = entry K i j := by
  let a₀ := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥(lowVertices A) = 5 by simp [low_count_110 h d edges])).symm
  let rank := fun u : Fin 25 => ∑ w ∈ lowVertices A, A u w
  let a := (Tuple.sort fun i => rank (a₀ i).1).trans a₀
  let f : Mat := fun i j => A (a i).1 (a j).1
  have hs : Monotone (fun i => rank (a i).1) := Tuple.monotone_sort (fun i => rank (a₀ i).1)
  have he (i) : row f i = rank (a i).1 := by
    unfold row rank
    rw [add5_eq, sum_over_L a]
  have hg : good f := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [row, add5_eq]
      have := low_degree_min h d a 0
      unfold f; omega
    · rw [he, he]; exact hs (by decide : (0 : Fin 5) ≤ 1)
    · rw [he, he]; exact hs (by decide : (1 : Fin 5) ≤ 2)
    · rw [he, he]; exact hs (by decide : (2 : Fin 5) ≤ 3)
    · rw [he, he]; exact hs (by decide : (3 : Fin 5) ≤ 4)
    · intro i j hne
      rw [add5_eq]
      have hn := deficit_nonnegative h (a i).1 (a j).1
      rw [spectrum_pair h a i j hne] at hn
      have hn' : 0 ≤ spectrumSum (2^5) (fun t => t.testBit i.val && t.testBit j.val)
          (spectrum a) := by
        apply Finset.sum_nonneg
        intro t _
        split <;> simp [spectrum]
      unfold f; omega
  have hh : plans.any (hit f) = true := by
    obtain ⟨b01,b02,b03,b04,b12,b13,b14,b23,b24,b34, hm⟩ := matrix_of h a
    change f = _ at hm
    rw [hm] at hg ⊢
    exact classified b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 hg
  obtain ⟨x,hx,hitx⟩ := List.any_eq_true.mp hh
  have hi := of_decide_eq_true (List.all_eq_true.mp inverse_checked x hx)
  let p : Equiv.Perm (Fin 5) := ⟨x.p, x.q, fun i => (hi i).2, fun i => (hi i).1⟩
  exact ⟨_, List.getElem_mem (l := low) (n := x.g.val) x.g.isLt,
    p.trans a, of_decide_eq_true hitx⟩

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

