module

public import LeapsInBounds.Proofs.BookRamseyWeighted

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey310Degree

open LeapsInBounds.Proofs.BookRamseyWeighted
open scoped BigOperators

/-- The nonnegative total deficit excludes maximum red degree at most eight
in a 25-vertex colouring avoiding the two books. -/
theorem exists_degree_ge_nine {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) :
    ∃ i, 9 ≤ deg A i := by
  by_contra! small
  have total : 0 ≤ ∑ i, beta 25 2 9 (deg A i) := by
    rw [← global_deficit_sum 2 9 h.symm]
    exact Finset.sum_nonneg (fun i _ => row_deficit_nonnegative h i)
  have point (i : Fin 25) : beta 25 2 9 (deg A i) ≤ -1 := by
    have hd : deg A i ≤ 8 := by have := small i; omega
    unfold beta
    norm_num
    nlinarith [sq_nonneg (deg A i - 8)]
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 25)))
    (fun i _ => point i)
  norm_num at bound
  omega

/-- The exact maximum-degree-nine case: every vertex has degree at most nine,
and at least one vertex has degree nine. -/
def MaximumRedDegreeNine (A : Fin 25 → Fin 25 → ℤ) : Prop :=
  (∀ i, deg A i ≤ 9) ∧ ∃ i, deg A i = 9

/-- The maximum-degree-ten branch, represented by a degree-ten vertex. -/
def HasRedDegreeTen (A : Fin 25 → Fin 25 → ℤ) : Prop :=
  ∃ i, deg A i = 10

/-- Under a degree-ten ceiling, the deficit identity forces a vertex of degree
nine or ten. -/
theorem exists_degree_nine_or_ten {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (hmax : ∀ i, deg A i ≤ 10) :
    ∃ i, deg A i = 9 ∨ deg A i = 10 := by
  obtain ⟨i, hi⟩ := exists_degree_ge_nine h
  have hupper := hmax i
  refine ⟨i, ?_⟩
  omega

/-- Every avoiding colouring with maximum red degree at most ten lies in one
of the two certified cases: maximum degree nine, or it has a degree-ten
vertex. This lemma is the degree-case interface used by the finite branch
certificates. -/
theorem degree_case_split {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (hmax : ∀ i, deg A i ≤ 10) :
    MaximumRedDegreeNine A ∨ HasRedDegreeTen A := by
  classical
  by_cases hten : HasRedDegreeTen A
  · exact Or.inr hten
  · left
    have ⟨v, hv⟩ := exists_degree_ge_nine h
    constructor
    · intro i
      by_contra hnot
      have hiupper := hmax i
      have hi10 : deg A i = 10 := by omega
      exact hten ⟨i, hi10⟩
    · refine ⟨v, ?_⟩
      have hvupper := hmax v
      have hvnot : deg A v ≠ 10 := by
        intro heq
        exact hten ⟨v, heq⟩
      omega

/-- Explicit inputs needed from the finite degree and SAT/LRAT certificates.
The fields keep the outstanding graph-theoretic and certificate proofs visible;
none is introduced as an axiom. -/
structure DegreeBranchCertificates : Prop where
  maximum_degree_le_ten :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≤ 10
  exclude_maximum_degree_nine :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → MaximumRedDegreeNine A → False
  exclude_degree_ten :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → HasRedDegreeTen A → False

/-- The two branch exclusions imply that no 25-vertex avoiding colouring
exists. -/
theorem no_avoiding_of_degree_branch_certificates
    (cert : DegreeBranchCertificates) (A : Fin 25 → Fin 25 → ℤ) :
    ¬ Avoiding 2 9 A := by
  intro h
  rcases degree_case_split h (cert.maximum_degree_le_ten A h) with h9 | h10
  · exact cert.exclude_maximum_degree_nine A h h9
  · exact cert.exclude_degree_ten A h h10

/-- Compose the explicit degree-branch certificates with the platform theorem
that turns absence of an avoiding matrix into the requested Ramsey upper
bound. -/
theorem upper_bound_3_10_25_of_degree_branch_certificates
    (cert : DegreeBranchCertificates) :
    LeapsInBounds.BookRamsey.UpperBound 3 10 25 := by
  exact upperBound_of_no_avoiding (N := 25) (r := 2) (b := 9)
    (by norm_num) (by norm_num) (no_avoiding_of_degree_branch_certificates cert)

/-- At degree ten the strict pointwise premise of the platform's
weighted-triangle criterion fails for every admissible parameter choice. -/
theorem strict_criterion_fails_at_ten (k w p : ℤ) (hw : 0 ≤ w) (hp : 0 ≤ p)
    (cap : w ≤ 3 * k - 25 - 2 * 2 - 1) :
    ¬ (3 * (max 0 (k - 10) * (2 * 10)) + p * beta 25 2 9 10 + 1 ≤
      w * (2 * 10 - beta 25 2 9 10)) := by
  have hk : 0 ≤ k - 10 := by omega
  rw [max_eq_right hk]
  norm_num [beta]
  omega

end LeapsInBounds.Proofs.BookRamsey310Degree
