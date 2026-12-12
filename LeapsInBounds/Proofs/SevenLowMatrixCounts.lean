module

public import LeapsInBounds.Proofs.BookRamseyMaxNine

@[expose] public section

/-!
# Exact counting on the two parts of a hypothetical 109-edge graph

This module is deliberately independent of the finite classification and the SAT
certificates. It proves the matrix-side degree and mixed-codegree equations used
by the linear CNF, including the special low vertex's inequality. The premises
are those of the 109-edge branch, not additional combinatorial assumptions.
-/

namespace LeapsInBounds.Proofs.SevenLowMatrixCounts

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine
open scoped BigOperators

variable {A : Fin 25 → Fin 25 → ℤ}

theorem mem_high_iff (u : Fin 25) :
    u ∈ highVertices A ↔ u ∉ lowVertices A := by
  simp [highVertices]

theorem low_degree {u : Fin 25} (hu : u ∈ lowVertices A) : deg A u = 8 := by
  simpa [lowVertices] using hu

theorem high_degree (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    {z : Fin 25} (hz : z ∈ highVertices A) : deg A z = 9 := by
  have hn := (mem_high_iff z).mp hz
  rcases degrees z with h8 | h9
  · exact (hn (by simp [lowVertices, h8])).elim
  · exact h9

theorem low_ne_high {u z : Fin 25} (hu : u ∈ lowVertices A)
    (hz : z ∈ highVertices A) : u ≠ z := by
  intro he
  subst z
  exact (mem_high_iff u).mp hz hu

theorem partition_sum (A : Fin 25 → Fin 25 → ℤ) (f : Fin 25 → ℤ) :
    (∑ w ∈ highVertices A, f w) + (∑ w ∈ lowVertices A, f w) = ∑ w, f w := by
  exact Finset.sum_sdiff (f := f) (Finset.subset_univ (lowVertices A))

/-- Degree inside the high part: each high vertex has degree nine. -/
theorem high_internal_degree (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    {z : Fin 25} (hz : z ∈ highVertices A) :
    (∑ w ∈ highVertices A, A z w) = 9 - lowInc A z := by
  have h := partition_sum A (A z)
  change (∑ w ∈ highVertices A, A z w) + lowInc A z = deg A z at h
  rw [high_degree degrees hz] at h
  omega

/-- Exact mixed-pair capacity, regardless of the spine colour. -/
theorem mixed_common_le (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    {u z : Fin 25} (hu : u ∈ lowVertices A) (hz : z ∈ highVertices A) :
    common A u z ≤ 3 - A u z := by
  have hd := deficit_nonnegative h u z
  have hdu := low_degree hu
  have hdz := high_degree degrees hz
  rcases h.binary u z with h0 | h1
  · have hc := blue_pair_red_common 2 9 u z (low_ne_high hu hz) h0
    rw [hdu, hdz] at hc
    norm_num at hc
    omega
  · have hc := red_common h u z h1
    omega

/-- An ordinary low vertex has a saturated row, including all mixed pairs. -/
theorem mixed_common_eq (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7)
    {u z : Fin 25} (hu : u ∈ lowVertices A) (hz : z ∈ highVertices A)
    (hthree : lowInc A u = 3) :
    common A u z = 3 - A u z := by
  have hd := pair_deficit_zero_of_row_zero h u z
    (low_degree_three_tight_109 degrees count u hu hthree)
  have hdu := low_degree hu
  have hdz := high_degree degrees hz
  rcases h.binary u z with h0 | h1
  · have hc := blue_pair_red_common 2 9 u z (low_ne_high hu hz) h0
    rw [hdu, hdz] at hc
    norm_num at hc
    omega
  · have hc := red_common h u z h1
    omega

/-- Split the full common-neighbour sum into the low and high parts. -/
theorem common_partition (h : Avoiding 2 9 A) (u v : Fin 25) :
    (∑ w ∈ highVertices A, A u w * A v w) +
      (∑ w ∈ lowVertices A, A u w * A v w) = common A u v := by
  have hp := partition_sum A (fun w => A u w * A v w)
  rw [hp]
  unfold common
  apply Finset.sum_congr rfl
  intro w _
  rw [h.symm w v]

/-- This is the residual pair count before subtracting the two triple attachments. -/
theorem low_pair_high_common (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7)
    {u v : Fin 25} (hu : u ∈ lowVertices A) (hv : v ∈ lowVertices A)
    (hne : u ≠ v) :
    (∑ w ∈ highVertices A, A u w * A v w) =
      2 - (∑ w ∈ lowVertices A, A u w * A v w) := by
  have hp := common_partition h u v
  rw [all_low_pairs_saturated_109 h degrees count u v hu hv hne] at hp
  omega

/-- The high-part mixed count is the CNF's remaining capacity. -/
theorem mixed_high_common_le (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    {u z : Fin 25} (hu : u ∈ lowVertices A) (hz : z ∈ highVertices A) :
    (∑ w ∈ highVertices A, A u w * A z w) ≤
      3 - A u z - (∑ w ∈ lowVertices A, A u w * A z w) := by
  have hp := common_partition h u z
  have hc := mixed_common_le h degrees hu hz
  omega

theorem mixed_high_common_eq (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7)
    {u z : Fin 25} (hu : u ∈ lowVertices A) (hz : z ∈ highVertices A)
    (hthree : lowInc A u = 3) :
    (∑ w ∈ highVertices A, A u w * A z w) =
      3 - A u z - (∑ w ∈ lowVertices A, A u w * A z w) := by
  have hp := common_partition h u z
  have hc := mixed_common_eq h degrees count hu hz hthree
  omega

/-- Each count of binary entries agrees with the cardinality of its one-fibre. -/
theorem binary_sum_eq_card {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, f x = 0 ∨ f x = 1) :
    (∑ x ∈ s, f x) = ((s.filter (fun x => f x = 1)).card : ℤ) := by
  classical
  calc
    (∑ x ∈ s, f x) = ∑ x ∈ s, if f x = 1 then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rcases hf x hx with h0 | h1
      · simp [h0]
      · simp [h1]
    _ = ((s.filter (fun x => f x = 1)).card : ℤ) := by
      rw [← Finset.sum_filter]
      simp

/-- Low incidence is exactly a number of low neighbours, not a signed weight. -/
theorem low_neighbor_card (h : Avoiding 2 9 A) (u : Fin 25) :
    ((lowVertices A).filter (fun w => A u w = 1)).card = (lowInc A u).toNat := by
  have he := binary_sum_eq_card (lowVertices A) (A u) (fun w _ => h.binary u w)
  change lowInc A u = _ at he
  omega

end LeapsInBounds.Proofs.SevenLowMatrixCounts
