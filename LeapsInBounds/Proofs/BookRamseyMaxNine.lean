module

public import LeapsInBounds.Proofs.BookRamseyPaperCounts
public import LeapsInBounds.Proofs.BookRamseyCover

@[expose] public section

/-!
# Order 25, maximum red degree at most nine: the four edge-count cases

This module follows Section 4 of the V1 preprint. It uses the existing
integer adjacency matrix representation and the upstream deficit identities.
It does not enumerate graphs, call a SAT solver, or assume a certificate result.

The reduction is conditional only on the two page caps and the degree-nine
ceiling. It is separate from the degree-ten/eight-cycle work.
-/

namespace LeapsInBounds.Proofs.BookRamseyMaxNine

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyPaperCounts

private theorem common_self {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (u : Fin 25) : common A u u = deg A u := by
  unfold common deg
  apply Finset.sum_congr rfl
  intro j _
  rw [h.symm j u]
  rcases h.binary u j with hz | ho <;> simp_all

/-- Sum of the red degrees of the red neighbours of a vertex of degree d.
This follows immediately by summing the red and blue codegree caps,
including the diagonal separately. -/
theorem neighbor_degree_budget {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (cap : ∀ v, deg A v ≤ 9) (u : Fin 25) :
    (∑ j, A u j * deg A j) ≤ -(deg A u)^2 + 32 * deg A u - 120 := by
  have point (j : Fin 25) :
      common A u j ≤ (deg A u - 5) + (7 - deg A u) * A u j +
        (if j = u then (5 : ℤ) else 0) := by
    by_cases hj : j = u
    · subst j
      rw [common_self h, h.loopless, if_pos rfl] <;> simp
    · rcases h.binary u j with hz | ho
      · have hb := blue_pair_capacity h u j (Ne.symm hj) hz
        have hd := cap j
        simp only [hz, mul_zero, add_zero, if_neg hj]
        omega
      · have hr := h.red_cap u j ho
        simp only [ho, mul_one, if_neg hj, add_zero]
        omega
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 25)))
    (fun j _ => point j)
  rw [common_row_sum] at hs
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hs
  have hd : (∑ j, A u j) = deg A u := rfl
  rw [hd] at hs
  norm_num at hs
  nlinarith only [hs]

private def penalty (d : ℤ) : ℤ := 3 * d^2 - 65 * d + 336

private theorem penalty_linear (d : ℤ) : 168 - 20 * d ≤ penalty d := by
  unfold penalty
  by_cases hd : d ≤ 7
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos
      (show d - 7 ≤ 0 by omega) (show d - 8 ≤ 0 by omega)]
  · nlinarith [mul_nonneg
      (show 0 ≤ d - 7 by omega) (show 0 ≤ d - 8 by omega)]

private theorem penalty_floor (d : ℤ) (hd : d ≤ 9) : -6 ≤ penalty d := by
  unfold penalty
  nlinarith [mul_nonneg (show 0 ≤ 9 - d by omega)
    (show 0 ≤ 38 - 3*d by omega)]

/-- In the maximum-nine branch there are no vertices of degree at most seven.
The root and its red and blue neighbours have separate penalty bounds.
At degree d ≤ 7 their total is at least
23(d-7)^2 + 209(7-d) + 2, contradicting the global degree budget. -/
theorem min_degree_eight {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (cap : ∀ v, deg A v ≤ 9) (u : Fin 25) :
    8 ≤ deg A u := by
  by_contra! hu
  have point (j : Fin 25) :
      -6 + 174 * A u j - 20 * (A u j * deg A j) +
        (if j = u then penalty (deg A u) + 6 else 0) ≤ penalty (deg A j) := by
    by_cases hj : j = u
    · subst j
      simp [h.loopless] <;> omega
    · rcases h.binary u j with hz | ho
      · have hh := penalty_floor (deg A j) (cap j)
        simp only [hz, mul_zero, zero_mul, sub_zero, add_zero, if_neg hj]
        exact hh
      · have hh := penalty_linear (deg A j)
        simp only [ho, one_mul, mul_one, if_neg hj, add_zero]
        omega
  have lower := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 25)))
    (fun j _ => point j)
  have total : (∑ j, penalty (deg A j)) ≤ 0 := by
    simpa only [penalty] using degree_budget h
  have combined := le_trans lower total
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at combined
  have hd : (∑ j, A u j) = deg A u := rfl
  rw [hd] at combined
  have neigh := neighbor_degree_budget h cap u
  unfold penalty at combined
  norm_num at combined
  have hu' : deg A u ≤ 7 := by omega
  nlinarith only [combined, neigh, hu', sq_nonneg (deg A u - 7)]

theorem degrees_eight_or_nine {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (cap : ∀ v, deg A v ≤ 9) (u : Fin 25) :
    deg A u = 8 ∨ deg A u = 9 := by
  have hl := min_degree_eight h cap u
  have hr := cap u
  omega

/-- The low vertices in Section 4. -/
def lowVertices (A : Fin 25 → Fin 25 → ℤ) : Finset (Fin 25) :=
  Finset.univ.filter (fun u => deg A u = 8)

/-- Number of red neighbours in the low vertex set. -/
def lowInc (A : Fin 25 → Fin 25 → ℤ) (u : Fin 25) : ℤ :=
  ∑ v ∈ lowVertices A, A u v

private theorem low_degree {A : Fin 25 → Fin 25 → ℤ} {u : Fin 25}
    (hu : u ∈ lowVertices A) : deg A u = 8 := by
  simpa [lowVertices] using hu

private theorem degree_indicator {A : Fin 25 → Fin 25 → ℤ}
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9) (u : Fin 25) :
    deg A u = 9 - ind (lowVertices A) u := by
  rcases degrees u with hu | hu <;> norm_num [hu, ind, lowVertices]

private theorem lowInc_indicator (A : Fin 25 → Fin 25 → ℤ) (u : Fin 25) :
    lowInc A u = ∑ v, A u v * ind (lowVertices A) v := by
  classical
  have hf : (Finset.univ.filter (fun v : Fin 25 => v ∈ lowVertices A)) =
      lowVertices A := by
    ext v
    simp
  calc
    lowInc A u = ∑ v : Fin 25, if v ∈ lowVertices A then A u v else 0 := by
      unfold lowInc
      rw [← Finset.sum_filter, hf]
    _ = _ := Finset.sum_congr rfl (fun v _ => by
      by_cases hv : v ∈ lowVertices A <;> simp [ind, hv])

/-- The global budget gives 14x ≤ 150, where x is the number of low vertices. -/
theorem low_count_at_most_ten {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9) :
    (lowVertices A).card ≤ 10 := by
  have point (u : Fin 25) : penalty (deg A u) = 14 * ind (lowVertices A) u - 6 := by
    rcases degrees u with hu | hu <;> norm_num [hu, penalty, ind, lowVertices]
  have total : (∑ u, penalty (deg A u)) ≤ 0 := by
    simpa only [penalty] using degree_budget h
  rw [Finset.sum_congr rfl (fun u _ => point u)] at total
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ind, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  omega

/-- Total red degree expressed in terms of the number of degree-eight vertices. -/
theorem degree_sum_low_count {A : Fin 25 → Fin 25 → ℤ}
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9) :
    (∑ u, deg A u) = 225 - ((lowVertices A).card : ℤ) := by
  rw [Finset.sum_congr rfl (fun u _ => degree_indicator degrees u)]
  simp [Finset.sum_sub_distrib, sum_ind, nsmul_eq_mul] <;> norm_num

/-- Weighted red-neighbour incidence, valid for either degree eight or nine. -/
theorem neighbor_weight_low {A : Fin 25 → Fin 25 → ℤ}
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9) (u : Fin 25) :
    (∑ j, A u j * deg A j) = 9 * deg A u - lowInc A u := by
  calc
    (∑ j, A u j * deg A j) =
        ∑ j, (9 * A u j - A u j * ind (lowVertices A) j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [degree_indicator degrees j]
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← lowInc_indicator] <;> rfl

/-- Exact total codegree deficit. This is stronger than equation (3) of the
paper with its path-component term omitted, and exposes the slack for later
classification and SAT constraints. -/
theorem row_deficit_formula {A : Fin 25 → Fin 25 → ℤ}
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9) (u : Fin 25) :
    rowDeficit 2 9 A u =
      22 * deg A u - (deg A u)^2 - 111 -
        ((lowVertices A).card : ℤ) + 2 * lowInc A u := by
  rw [deficit_row_sum 2 9 A u, degree_sum_low_count degrees,
    neighbor_weight_low degrees u]
  norm_num <;> ring

theorem low_row_deficit {A : Fin 25 → Fin 25 → ℤ}
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (u : Fin 25) (hu : u ∈ lowVertices A) :
    rowDeficit 2 9 A u = 1 - ((lowVertices A).card : ℤ) + 2 * lowInc A u := by
  rw [row_deficit_formula degrees u, low_degree hu] <;> norm_num

theorem high_row_deficit {A : Fin 25 → Fin 25 → ℤ}
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (u : Fin 25) (hu : u ∉ lowVertices A) :
    rowDeficit 2 9 A u = 6 - ((lowVertices A).card : ℤ) + 2 * lowInc A u := by
  have du : deg A u = 9 := by
    rcases degrees u with h8 | h9
    · exact False.elim (hu (by simp [lowVertices, h8]))
    · exact h9
  rw [row_deficit_formula degrees u, du] <;> norm_num

/-- Every low vertex has at least (x-1)/2 low neighbours. -/
theorem low_internal_budget {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (u : Fin 25) (hu : u ∈ lowVertices A) :
    ((lowVertices A).card : ℤ) - 1 ≤ 2 * lowInc A u := by
  have hh := row_deficit_nonnegative h u
  rw [low_row_deficit degrees u hu] at hh
  omega

/-- Each individual pair deficit is bounded above by its row deficit. -/
theorem deficit_le_rowDeficit {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (u v : Fin 25) :
    deficit 2 9 A u v ≤ rowDeficit 2 9 A u := by
  unfold rowDeficit
  exact Finset.single_le_sum (fun j _ => deficit_nonnegative h u j) (Finset.mem_univ v)

/-- If the row budget is tight, every individual spine is tight. -/
theorem pair_deficit_zero_of_row_zero {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (u v : Fin 25) (zero : rowDeficit 2 9 A u = 0) :
    deficit 2 9 A u v = 0 := by
  have leRow := deficit_le_rowDeficit h u v
  have nonneg := deficit_nonnegative h u v
  omega

/-- A tight low row forces every distinct low-low pair in that row to
have exactly two common red neighbours, independent of spine colour. -/
theorem low_pair_saturated {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (u v : Fin 25) (hu : u ∈ lowVertices A)
    (hv : v ∈ lowVertices A) (uv : u ≠ v) (zero : rowDeficit 2 9 A u = 0) :
    common A u v = 2 := by
  have hd := pair_deficit_zero_of_row_zero h u v zero
  rcases h.binary u v with hz | ho
  · have eqn := blue_pair_red_common (A := A) 2 9 u v uv hz
    rw [low_degree hu, low_degree hv, hd] at eqn
    norm_num at eqn
    exact eqn
  · have eqn := red_common h u v ho
    rw [hd] at eqn
    omega

/-- The low-incidence sum counts the same red incidences by the low endpoint. -/
theorem low_incidence_sum {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) :
    (∑ z, lowInc A z) = 8 * ((lowVertices A).card : ℤ) := by
  unfold lowInc
  rw [Finset.sum_comm]
  calc
    (∑ v ∈ lowVertices A, ∑ z, A z v) = ∑ v ∈ lowVertices A, deg A v := by
      apply Finset.sum_congr rfl
      intro v _
      unfold deg
      exact Finset.sum_congr rfl (fun z _ => h.symm z v)
    _ = ∑ v ∈ lowVertices A, (8 : ℤ) :=
      Finset.sum_congr rfl (fun v hv => low_degree hv)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- Count ordered (possibly equal) low pairs with a common red neighbour. -/
theorem low_square_sum {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) :
    (∑ u ∈ lowVertices A, ∑ v ∈ lowVertices A, common A u v) =
      ∑ z, (lowInc A z)^2 := by
  unfold common
  calc
    (∑ u ∈ lowVertices A, ∑ v ∈ lowVertices A, ∑ z, A u z * A z v) =
      ∑ u ∈ lowVertices A, ∑ z, ∑ v ∈ lowVertices A, A u z * A z v := by
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_comm
    _ = ∑ z, ∑ u ∈ lowVertices A, ∑ v ∈ lowVertices A, A u z * A z v :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      unfold lowInc
      simp only [← Finset.mul_sum]
      rw [← Finset.sum_mul, pow_two]
      congr 1
      exact Finset.sum_congr rfl (fun u _ => h.symm u z)

/-- Distinct low vertices have at most two common red neighbours, regardless
of the colour of their spine. On the diagonal the codegree is eight. -/
theorem low_square_budget {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) :
    (∑ z, (lowInc A z)^2) ≤
      ((lowVertices A).card : ℤ) * (2 * ((lowVertices A).card : ℤ) + 6) := by
  classical
  have point (u v : Fin 25) (hu : u ∈ lowVertices A) (hv : v ∈ lowVertices A) :
      common A u v ≤ 2 + (if v = u then (6 : ℤ) else 0) := by
    by_cases he : v = u
    · subst v
      rw [common_self h, low_degree hu, if_pos rfl] <;> norm_num
    · rw [if_neg he, add_zero]
      rcases h.binary u v with hz | ho
      · have hh := blue_pair_capacity h u v (Ne.symm he) hz
        rw [low_degree hu, low_degree hv] at hh
        norm_num at hh
        exact hh
      · exact h.red_cap u v ho
  have row (u : Fin 25) (hu : u ∈ lowVertices A) :
      (∑ v ∈ lowVertices A, common A u v) ≤
        2 * ((lowVertices A).card : ℤ) + 6 := by
    have hh := Finset.sum_le_sum (s := lowVertices A) (fun v hv => point u v hu hv)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite_eq', hu, ite_true] at hh
    linarith
  have hh := Finset.sum_le_sum (s := lowVertices A) (fun u hu => row u hu)
  rw [low_square_sum h] at hh
  simpa only [Finset.sum_const, nsmul_eq_mul] using hh

/-- The nine-low-vertex case is impossible: the doubled distinct-pair count
is at least 156 by the existing budget lemma but at most 144 by page caps. -/
theorem low_count_ne_nine {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9) :
    (lowVertices A).card ≠ 9 := by
  intro hx
  have incidences := low_incidence_sum h
  rw [hx] at incidences
  norm_num at incidences
  have internal (u : Fin 25) (hu : u ∈ lowVertices A) : 4 ≤ lowInc A u := by
    have hh := low_internal_budget h degrees u hu
    rw [hx] at hh
    omega
  have lower := nine_low_pair_budget (lowVertices A) (lowInc A) hx internal incidences
  have upper := low_square_budget h
  rw [hx] at upper
  norm_num at upper
  have eqn : (∑ z, lowInc A z * (lowInc A z - 1)) =
      (∑ z, (lowInc A z)^2) - ∑ z, lowInc A z := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  rw [eqn, incidences] at lower
  omega

/-- The actual red edge count: count each unordered pair once. -/
def redEdgeCount (A : Fin 25 → Fin 25 → ℤ) : ℤ :=
  ∑ u : Fin 25, ∑ v : Fin 25, if u < v then A u v else 0

/-- Handshaking on any induced vertex set, with each red pair counted once. -/
private theorem handshake_finset {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (S : Finset (Fin 25)) :
    (∑ u ∈ S, ∑ v ∈ S, A u v) =
      2 * (∑ u ∈ S, ∑ v ∈ S, if u < v then A u v else 0) := by
  let e : ℤ := ∑ u ∈ S, ∑ v ∈ S, if u < v then A u v else 0
  have point (u v : Fin 25) : A u v =
      (if u < v then A u v else 0) + (if v < u then A u v else 0) := by
    rcases lt_trichotomy u v with huv | he | hvu
    · simp [huv, not_lt_of_ge huv.le]
    · subst v
      simp [h.loopless]
    · simp [hvu, not_lt_of_ge hvu.le]
  have split : (∑ u ∈ S, ∑ v ∈ S, A u v) =
      ∑ u ∈ S, ∑ v ∈ S,
        ((if u < v then A u v else 0) + (if v < u then A u v else 0)) := by
    exact Finset.sum_congr rfl (fun u _ =>
      Finset.sum_congr rfl (fun v _ => point u v))
  have rev : (∑ u ∈ S, ∑ v ∈ S, if v < u then A u v else 0) = e := by
    unfold e
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [h.symm v u]
  simp only [Finset.sum_add_distrib] at split
  rw [rev] at split
  change _ = e + e at split
  change _ = 2 * e
  omega

/-- The handshaking identity for the full graph. -/
theorem degree_sum_eq_twice_edges {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) :
    (∑ u, deg A u) = 2 * redEdgeCount A := by
  exact handshake_finset h Finset.univ

/-- The precise reduction to the four edge-count cases of Table 1.
No search or degree-ten theorem is assumed. -/
theorem max_nine_edge_counts {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (cap : ∀ u, deg A u ≤ 9) :
    redEdgeCount A = 109 ∨ redEdgeCount A = 110 ∨
      redEdgeCount A = 111 ∨ redEdgeCount A = 112 := by
  have degrees := degrees_eight_or_nine h cap
  have count := low_count_at_most_ten h degrees
  have notNine := low_count_ne_nine h degrees
  have total := degree_sum_low_count degrees
  have handshake := degree_sum_eq_twice_edges h
  omega

/-- Graph-facing version for the shared PageCaps classification interface. -/
theorem graph_max_nine_edge_counts (G : SimpleGraph (Fin 25))
    (caps : LeapsInBounds.Proofs.BookRamseyCover.PageCaps 3 10 G)
    (cap : ∀ u, deg (graphMatrix G) u ≤ 9) :
    redEdgeCount (graphMatrix G) = 109 ∨ redEdgeCount (graphMatrix G) = 110 ∨
      redEdgeCount (graphMatrix G) = 111 ∨ redEdgeCount (graphMatrix G) = 112 := by
  have hr := (LeapsInBounds.Proofs.BookRamseyPageCaps.avoids_iff_page_cap G).2 caps.1
  have hb := (LeapsInBounds.Proofs.BookRamseyPageCaps.avoids_iff_page_cap Gᶜ).2 caps.2
  exact max_nine_edge_counts
    (avoiding_graphMatrix (by norm_num) (by norm_num) G hr hb) cap

/-! ## Section 4.1: the 109-edge branch -/

/-- Exactly seven degree-eight vertices in the 109-edge branch. -/
theorem low_count_109 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 109) : (lowVertices A).card = 7 := by
  have total := degree_sum_low_count degrees
  have handshake := degree_sum_eq_twice_edges h
  rw [edges] at handshake
  omega

private theorem low_inc_min_109 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) (u : Fin 25)
    (hu : u ∈ lowVertices A) : 3 ≤ lowInc A u := by
  have hh := low_internal_budget h degrees u hu
  rw [count] at hh
  omega

/-- No high vertex has an empty low attachment in the 109-edge branch. -/
theorem high_inc_min_109 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) (u : Fin 25)
    (hu : u ∉ lowVertices A) : 1 ≤ lowInc A u := by
  have hh := row_deficit_nonnegative h u
  rw [high_row_deficit degrees u hu, count] at hh
  omega

/-- Excess over the elementary pair-count lower bound, doubled.
For a low vertex it is k(k-3), and for a high vertex (k-1)(k-2). -/
private def excess109 (A : Fin 25 → Fin 25 → ℤ) (u : Fin 25) : ℤ :=
  (lowInc A u)^2 - 3 * lowInc A u + 2 * (1 - ind (lowVertices A) u)

private theorem excess109_nonneg {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) (u : Fin 25) :
    0 ≤ excess109 A u := by
  by_cases hu : u ∈ lowVertices A
  · have k := low_inc_min_109 h degrees count u hu
    simp only [excess109, ind, if_pos hu]
    nlinarith [mul_nonneg (show 0 ≤ lowInc A u by omega)
      (show 0 ≤ lowInc A u - 3 by omega)]
  · have k := high_inc_min_109 h degrees count u hu
    by_cases hk : lowInc A u = 1
    · norm_num [excess109, ind, hu, hk]
    · have k2 : 2 ≤ lowInc A u := by omega
      simp only [excess109, ind, if_neg hu]
      nlinarith [mul_nonneg (show 0 ≤ lowInc A u - 1 by omega)
        (show 0 ≤ lowInc A u - 2 by omega)]

/-- Only eight units of doubled excess are available over all 25 vertices. -/
private theorem excess109_budget {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (count : (lowVertices A).card = 7) :
    (∑ u, excess109 A u) ≤ 8 := by
  have sq := low_square_budget h
  have inc := low_incidence_sum h
  rw [count] at sq inc
  norm_num at sq inc
  unfold excess109
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ind, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, count]
  norm_num <;> omega

/-- Each low vertex has exactly three or four neighbours among the seven
low vertices. A degree of five would alone use at least ten excess units. -/
theorem low_inc_109_three_or_four {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) (u : Fin 25)
    (hu : u ∈ lowVertices A) : lowInc A u = 3 ∨ lowInc A u = 4 := by
  have k3 := low_inc_min_109 h degrees count u hu
  have hle : excess109 A u ≤ ∑ z, excess109 A z :=
    Finset.single_le_sum (fun z _ => excess109_nonneg h degrees count z) (Finset.mem_univ u)
  have ub := le_trans hle (excess109_budget h count)
  simp only [excess109, ind, if_pos hu] at ub
  have k4 : lowInc A u ≤ 4 := by
    by_contra! hk
    have k5 : 5 ≤ lowInc A u := by omega
    nlinarith [mul_nonneg (show 0 ≤ lowInc A u - 5 by omega)
      (show 0 ≤ lowInc A u + 2 by omega)]
  omega

/-- The induced seven-vertex low graph has total degree 22.
The excess budget allows at most two degree-four vertices and handshaking
forces their number to be odd. -/
theorem low_inc_sum_109 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) :
    (∑ u ∈ lowVertices A, lowInc A u) = 22 := by
  have lower := Finset.sum_le_sum (s := lowVertices A)
    (fun u hu => low_inc_min_109 h degrees count u hu)
  simp only [Finset.sum_const, nsmul_eq_mul, count] at lower
  norm_num at lower
  have sub : (∑ u ∈ lowVertices A, excess109 A u) ≤
      ∑ u, excess109 A u := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun u _ _ => excess109_nonneg h degrees count u)
  have budget := le_trans sub (excess109_budget h count)
  have eqn : (∑ u ∈ lowVertices A, excess109 A u) =
      ∑ u ∈ lowVertices A, (4 * lowInc A u - 12) := by
    apply Finset.sum_congr rfl
    intro u hu
    rcases low_inc_109_three_or_four h degrees count u hu with h3 | h4
    · norm_num [excess109, ind, hu, h3]
    · norm_num [excess109, ind, hu, h4]
  rw [eqn] at budget
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, count] at budget
  norm_num at budget
  have even := handshake_finset h (lowVertices A)
  change (∑ u ∈ lowVertices A, lowInc A u) =
    2 * (∑ u ∈ lowVertices A, ∑ v ∈ lowVertices A,
      if u < v then A u v else 0) at even
  omega

/-- The low graph has internal degree multiset 3^6, 4. -/
theorem unique_degree_four_109 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) :
    ((lowVertices A).filter (fun u => lowInc A u = 4)).card = 1 := by
  have eqn : (∑ u ∈ lowVertices A, lowInc A u) =
      ∑ u ∈ lowVertices A, (3 + if lowInc A u = 4 then (1 : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro u hu
    rcases low_inc_109_three_or_four h degrees count u hu with h3 | h4
    · norm_num [h3]
    · norm_num [h4]
  rw [low_inc_sum_109 h degrees count] at eqn
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, count] at eqn
  rw [← Finset.sum_filter] at eqn
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at eqn
  omega

/-- All degree-three low vertices have saturated rows in this branch. -/
theorem low_degree_three_tight_109 {A : Fin 25 → Fin 25 → ℤ}
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) (u : Fin 25)
    (hu : u ∈ lowVertices A) (three : lowInc A u = 3) :
    rowDeficit 2 9 A u = 0 := by
  rw [low_row_deficit degrees u hu, count, three] <;> norm_num

/-! ## Section 4.1 continued: exterior attachment size distribution -/

private theorem common_symm_109 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (u v : Fin 25) : common A u v = common A v u := by
  unfold common
  apply Finset.sum_congr rfl
  intro z _
  rw [h.symm u z, h.symm z v]
  ring

/-- All 21 distinct low pairs have codegree exactly two: at least one
endpoint has internal degree three, so its row deficit vanishes. -/
theorem all_low_pairs_saturated_109 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) (u v : Fin 25)
    (hu : u ∈ lowVertices A) (hv : v ∈ lowVertices A) (uv : u ≠ v) :
    common A u v = 2 := by
  rcases low_inc_109_three_or_four h degrees count u hu with h3 | h4
  · exact low_pair_saturated h u v hu hv uv
      (low_degree_three_tight_109 degrees count u hu h3)
  · rcases low_inc_109_three_or_four h degrees count v hv with v3 | v4
    · rw [common_symm_109 h u v]
      exact low_pair_saturated h v u hv hu (Ne.symm uv)
        (low_degree_three_tight_109 degrees count v hv v3)
    · have unique : ((lowVertices A).filter (fun z => lowInc A z = 4)).card ≤ 1 := by
        rw [unique_degree_four_109 h degrees count]
      have eq := Finset.card_le_one.mp unique u
        (Finset.mem_filter.mpr ⟨hu, h4⟩) v (Finset.mem_filter.mpr ⟨hv, v4⟩)
      exact (uv eq).elim

/-- The full second moment is 7*8 + 7*6*2 = 140. -/
theorem low_inc_square_sum_109 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) :
    (∑ z, (lowInc A z)^2) = 140 := by
  have point (u v : Fin 25) (hu : u ∈ lowVertices A) (hv : v ∈ lowVertices A) :
      common A u v = 2 + (if v = u then (6 : ℤ) else 0) := by
    by_cases he : v = u
    · subst v
      rw [common_self h, low_degree hu, if_pos rfl] <;> norm_num
    · rw [if_neg he, add_zero]
      exact all_low_pairs_saturated_109 h degrees count u v hu hv (Ne.symm he)
  have row (u : Fin 25) (hu : u ∈ lowVertices A) :
      (∑ v ∈ lowVertices A, common A u v) = 20 := by
    rw [Finset.sum_congr rfl (fun v hv => point u v hu hv)]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite_eq', hu, ite_true, count]
    norm_num
  rw [← low_square_sum h]
  rw [Finset.sum_congr rfl (fun u hu => row u hu)]
  norm_num [count, nsmul_eq_mul]

/-- Exterior vertices in the maximum-nine branch. -/
def highVertices (A : Fin 25 → Fin 25 → ℤ) : Finset (Fin 25) :=
  Finset.univ \ lowVertices A

@[simp] theorem mem_highVertices {A : Fin 25 → Fin 25 → ℤ} {u : Fin 25} :
    u ∈ highVertices A ↔ u ∉ lowVertices A := by simp [highVertices]

theorem high_count_109 {A : Fin 25 → Fin 25 → ℤ}
    (count : (lowVertices A).card = 7) : (highVertices A).card = 18 := by
  unfold highVertices
  rw [Finset.card_sdiff, Finset.inter_univ, count, Finset.card_univ, Fintype.card_fin]

private theorem sum_partition_low_high (A : Fin 25 → Fin 25 → ℤ) (f : Fin 25 → ℤ) :
    (∑ z ∈ highVertices A, f z) + (∑ z ∈ lowVertices A, f z) = ∑ z, f z := by
  exact Finset.sum_sdiff (f := f) (Finset.subset_univ (lowVertices A))

/-- The exterior attachment sizes have first moment 34 and second moment 70,
equivalently a total of 18 unordered pair incidences. -/
theorem high_inc_moments_109 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) :
    (∑ z ∈ highVertices A, lowInc A z) = 34 ∧
      (∑ z ∈ highVertices A, (lowInc A z)^2) = 70 := by
  have low1 := low_inc_sum_109 h degrees count
  have low2 : (∑ z ∈ lowVertices A, (lowInc A z)^2) = 70 := by
    have point (z : Fin 25) (hz : z ∈ lowVertices A) :
        (lowInc A z)^2 = 7 * lowInc A z - 12 := by
      rcases low_inc_109_three_or_four h degrees count z hz with h3 | h4
      · norm_num [h3]
      · norm_num [h4]
    rw [Finset.sum_congr rfl (fun z hz => point z hz)]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, count, low1]
    norm_num
  have first := low_incidence_sum h
  rw [count] at first
  norm_num at first
  have second := low_inc_square_sum_109 h degrees count
  have split1 := sum_partition_low_high A (lowInc A)
  have split2 := sum_partition_low_high A (fun z => (lowInc A z)^2)
  constructor <;> omega

/-- The sum of doubled convex excess over the exterior vertices is exactly
four. This is a convenient bounded-budget representation for the next step. -/
theorem high_excess_109 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) :
    (∑ z ∈ highVertices A, (lowInc A z - 1) * (lowInc A z - 2)) = 4 := by
  obtain ⟨first, second⟩ := high_inc_moments_109 h degrees count
  have point (z : Fin 25) :
      (lowInc A z - 1) * (lowInc A z - 2) =
        (lowInc A z)^2 - 3 * lowInc A z + 2 := by ring
  rw [Finset.sum_congr rfl (fun z _ => point z)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, first, second, high_count_109 count]
  norm_num

/-- Every exterior attachment has size one, two or three. -/
theorem high_inc_109_range {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) (u : Fin 25) (hu : u ∈ highVertices A) :
    1 ≤ lowInc A u ∧ lowInc A u ≤ 3 := by
  have lower := high_inc_min_109 h degrees count u (mem_highVertices.mp hu)
  refine ⟨lower, ?_⟩
  have nn (z : Fin 25) (hz : z ∈ highVertices A) :
      0 ≤ (lowInc A z - 1) * (lowInc A z - 2) := by
    have h1 := high_inc_min_109 h degrees count z (mem_highVertices.mp hz)
    by_cases eq : lowInc A z = 1
    · simp [eq]
    · exact mul_nonneg (by omega) (by omega)
  have ub := Finset.single_le_sum nn hu
  rw [high_excess_109 h degrees count] at ub
  by_contra! bad
  nlinarith only [ub, bad, mul_nonneg (show 0 ≤ lowInc A u - 4 by omega)
    (show 0 ≤ lowInc A u + 1 by omega)]

private theorem sum_indicator_on (S : Finset (Fin 25)) (p : Fin 25 → Prop)
    [DecidablePred p] :
    (∑ z ∈ S, if p z then (1 : ℤ) else 0) = ((S.filter p).card : ℤ) := by
  rw [← Finset.sum_filter]
  simp

/-- Expand a moment on exterior vertices by the three permitted sizes. -/
private theorem high_moment_by_size_109 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) (f : ℤ → ℤ) :
    (∑ z ∈ highVertices A, f (lowInc A z)) =
      f 1 * (((highVertices A).filter (fun z => lowInc A z = 1)).card : ℤ) +
      f 2 * (((highVertices A).filter (fun z => lowInc A z = 2)).card : ℤ) +
      f 3 * (((highVertices A).filter (fun z => lowInc A z = 3)).card : ℤ) := by
  have point (z : Fin 25) (hz : z ∈ highVertices A) :
      f (lowInc A z) =
        f 1 * (if lowInc A z = 1 then (1 : ℤ) else 0) +
        f 2 * (if lowInc A z = 2 then (1 : ℤ) else 0) +
        f 3 * (if lowInc A z = 3 then (1 : ℤ) else 0) := by
    obtain ⟨lo, hi⟩ := high_inc_109_range h degrees count z hz
    have cases : lowInc A z = 1 ∨ lowInc A z = 2 ∨ lowInc A z = 3 := by omega
    rcases cases with e | e | e <;> norm_num [e]
  rw [Finset.sum_congr rfl (fun z hz => point z hz)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_indicator_on]

/-- Exact exterior attachment histogram: four singletons, twelve pairs,
and two triples. This is the size distribution used in the 109-edge
attachment-design enumeration of the preprint. -/
theorem high_attachment_histogram_109 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) :
    ((highVertices A).filter (fun z => lowInc A z = 1)).card = 4 ∧
    ((highVertices A).filter (fun z => lowInc A z = 2)).card = 12 ∧
    ((highVertices A).filter (fun z => lowInc A z = 3)).card = 2 := by
  obtain ⟨first, second⟩ := high_inc_moments_109 h degrees count
  have h0 := high_moment_by_size_109 h degrees count (fun _ => (1 : ℤ))
  have h1 := high_moment_by_size_109 h degrees count (fun k => k)
  have h2 := high_moment_by_size_109 h degrees count (fun k => k^2)
  simp only [Finset.sum_const, nsmul_eq_mul, high_count_109 count, one_mul] at h0
  simp only [one_mul] at h1
  simp only [one_pow, one_mul] at h2
  rw [first] at h1
  rw [second] at h2
  norm_num at h0 h1 h2
  omega

/-- Graph-facing structural interface for the 109-edge classification. The
ceiling and edge-count hypotheses are the branch premises, not new axioms. -/
theorem graph_attachment_histogram_109 (G : SimpleGraph (Fin 25))
    (caps : LeapsInBounds.Proofs.BookRamseyCover.PageCaps 3 10 G)
    (cap : ∀ u, deg (graphMatrix G) u ≤ 9)
    (edges : redEdgeCount (graphMatrix G) = 109) :
    ((highVertices (graphMatrix G)).filter (fun z => lowInc (graphMatrix G) z = 1)).card = 4 ∧
    ((highVertices (graphMatrix G)).filter (fun z => lowInc (graphMatrix G) z = 2)).card = 12 ∧
    ((highVertices (graphMatrix G)).filter (fun z => lowInc (graphMatrix G) z = 3)).card = 2 := by
  have hr := (LeapsInBounds.Proofs.BookRamseyPageCaps.avoids_iff_page_cap G).2 caps.1
  have hb := (LeapsInBounds.Proofs.BookRamseyPageCaps.avoids_iff_page_cap Gᶜ).2 caps.2
  have h : Avoiding 2 9 (graphMatrix G) :=
    avoiding_graphMatrix (by norm_num) (by norm_num) G hr hb
  have degrees := degrees_eight_or_nine h cap
  exact high_attachment_histogram_109 h degrees (low_count_109 h degrees edges)

#print axioms min_degree_eight
#print axioms max_nine_edge_counts
#print axioms graph_max_nine_edge_counts
#print axioms row_deficit_formula
#print axioms unique_degree_four_109
#print axioms low_degree_three_tight_109
#print axioms all_low_pairs_saturated_109
#print axioms high_attachment_histogram_109
#print axioms graph_attachment_histogram_109

end LeapsInBounds.Proofs.BookRamseyMaxNine
