module

public import LeapsInBounds.Proofs.BookRamseyWeighted

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyPaperCounts

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted

/-- Equation (1) on a blue pair; the red-pair case is exactly `h.red_cap`. -/
theorem blue_pair_capacity {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (u v : Fin 25) (uv : u ≠ v) (blue : A u v = 0) :
    common A u v ≤ deg A u + deg A v - 14 := by
  have identity := blue_pair_red_common (A := A) 2 9 u v uv blue
  have available := deficit_nonnegative h u v
  norm_num at identity
  omega

/-- Equation (2), obtained from the upstream total deficit identity. -/
theorem degree_budget {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) :
    (∑ v, (3 * deg A v ^ 2 - 65 * deg A v + 336)) ≤ 0 := by
  have total : 0 ≤ ∑ v, beta 25 2 9 (deg A v) := by
    rw [← global_deficit_sum 2 9 h.symm]
    exact Finset.sum_nonneg (fun v _ => row_deficit_nonnegative h v)
  have eqn (d : ℤ) : 3 * d ^ 2 - 65 * d + 336 = - beta 25 2 9 d := by
    unfold beta
    push_cast
    ring
  simpa only [eqn, Finset.sum_neg_distrib, neg_nonpos] using total

/-- Section 3.1: a single strictly separating integer score on every admissible
attachment rules out any collection of those attachments obeying the total budget. -/
theorem excludes_attachment_profile {V Mask : Type*} (outside : Finset V)
    (nonempty : outside.Nonempty) (allowed : Mask → Prop) (charge : Mask → ℤ) (budget : ℤ)
    (separates : ∀ m, allowed m → budget < (outside.card : ℤ) * charge m) :
    ¬ ∃ f : V → Mask, (∀ v ∈ outside, allowed (f v)) ∧
      ∑ v ∈ outside, charge (f v) ≤ budget := by
  rintro ⟨f, admissible, total⟩
  have point (v) (hv : v ∈ outside) := separates (f v) (admissible v hv)
  obtain ⟨v, hv⟩ := nonempty
  have strict := Finset.sum_lt_sum (fun i hi => (point i hi).le) ⟨v, hv, point v hv⟩
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at strict
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left total (Int.natCast_nonneg _))) strict

/-- Section 4: if nine low vertices have at least four low neighbours each
and the total number of incidences is 72, the doubled low-pair codegree sum
is at least 156. The spine capacity allows at most 144. -/
theorem nine_low_pair_budget (low : Finset (Fin 25)) (k : Fin 25 → ℤ)
    (size : low.card = 9) (internal : ∀ z ∈ low, 4 ≤ k z) (incidences : ∑ z, k z = 72) :
    156 ≤ ∑ z, k z * (k z - 1) := by
  classical
  have indicators : (∑ z : Fin 25, if z ∈ low then (1 : ℤ) else 0) = 9 := by simp [size]
  have point (z : Fin 25) :
      4 * k z - 6 + 2 * (if z ∈ low then (1 : ℤ) else 0) ≤ k z * (k z - 1) := by
    split_ifs with hz
    · have h := internal z hz
      nlinarith [mul_nonneg (show 0 ≤ k z - 4 by omega) (show 0 ≤ k z - 1 by omega)]
    · by_cases h : k z ≤ 2
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show k z - 2 ≤ 0 by omega)
          (show k z - 3 ≤ 0 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ k z - 2 by omega) (show 0 ≤ k z - 3 by omega)]
  have summed := Finset.sum_le_sum (s := Finset.univ) (fun z _ => point z)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    incidences, indicators, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at summed
  norm_num at summed
  exact summed

end LeapsInBounds.Proofs.BookRamseyPaperCounts
