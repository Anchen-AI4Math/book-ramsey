module

public import LeapsInBounds.Proofs.BookRamseyWeighted

@[expose] public section

/-!
# Section 3.1: no vertex of red degree thirteen or more

This module formalises the hand argument of Section 3.1 of the preprint: in a
two-colouring of `K₂₅` with red page cap `2` and blue page cap `9`, every vertex
has red degree at most twelve.

The proof uses the stronger variant of the paper's argument in which the
thirteen chosen red neighbours `S` of `v` leave *all* eleven remaining vertices
in `T = univ \ insert v S`, rather than only nine of them.  With that choice the
lower and the upper bound contradict each other directly, and the auxiliary
estimate `e ≤ 13` of the paper is not needed.

Write `A` for the red adjacency matrix, `dH u` for the red degree of `u` inside
`S`, `cH u w` for the number of common red neighbours of `u` and `w` inside `S`,
`E2` for the number of ordered red edges inside `S`, `T3` for the number of
ordered red triangles inside `S` and `Q2` for `∑ u, dH u ^ 2`.

For a page `z ∈ T`, `contrib A z u w` is the weighted incidence contributed by
`z` to the ordered pair `(u, w)` of `S`: weight two on a red spine with a red
page, weight one on a blue spine with a blue page.  Summing over `S × S` and
separating the diagonal gives

* `pageSum_eq`: the double sum equals
  `2·E2 − 4·∑ u, (1 − A z u)·dH u + h2z z + bS z ^ 2`;
* `pageSum_lower`: since `dH u ≤ 2` and `h2z z ≥ 0`, the double sum is at least
  `2·E2 − 20 + bS z`, using `(b − 4)(b − 5) ≥ 0` for the integer `b = bS z`;
* `capSum_eq`: the total capacity of the pairs of `S` is
  `30·E2 − T3 − 3·Q2 − 338`, and removing the diagonal leaves
  `29·E2 − T3 − 3·Q2 − 312`;
* `contrib_sum_le_spineCap`: every off-diagonal pair of `S` is bounded by its
  capacity, from the red page cap on a red spine and from the blue page cap on a
  blue spine.

Combining the eleven vertices of `T` with `Q2 ≥ 3·E2 − 26` and `T3 ≥ 0` gives
`9·E2 + 14 ≤ 7·E2`, which is impossible.

The only import is `BookRamseyWeighted`, so that this module can be imported by
the integration layer `BookRamseyUpper25` without creating a cycle.
-/

namespace LeapsInBounds.Proofs.BookRamseyDegreeTwelve

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted

/-- Red degree of `u` inside `S`. -/
def dH (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (u : Fin 25) : ℤ :=
  ∑ w ∈ S, A u w

/-- Number of common red neighbours of `u` and `w` inside `S`. -/
def cH (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (u w : Fin 25) : ℤ :=
  ∑ x ∈ S, A u x * A x w

/-- Weighted incidence contributed by the page `z` to the ordered pair `(u, w)`
of `S`: two on a red spine with a red page, one on a blue spine with a blue
page. -/
def contrib (A : Fin 25 → Fin 25 → ℤ) (z u w : Fin 25) : ℤ :=
  2 * A u w * A z u * A z w + (1 - A u w) * (1 - A z u) * (1 - A z w)

/-- Capacity of the ordered pair `(u, w)` of `S` for pages outside `S ∪ {v}`:
what the two page caps leave available. -/
def spineCap (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (u w : Fin 25) : ℤ :=
  2 * A u w * (1 - cH A S u w) + (1 - A u w) * (dH A S u + dH A S w - cH A S u w - 2)

/-- Number of ordered red edges inside `S`. -/
def E2 (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) : ℤ :=
  ∑ u ∈ S, ∑ w ∈ S, A u w

/-- Number of ordered red triangles inside `S`. -/
def T3 (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) : ℤ :=
  ∑ u ∈ S, ∑ w ∈ S, ∑ x ∈ S, A u w * A u x * A x w

/-- Sum of the squares of the red degrees inside `S`. -/
def Q2 (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) : ℤ :=
  ∑ u ∈ S, (dH A S u) ^ 2

/-- Blue degree of `z` inside `S`. -/
def bS (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (z : Fin 25) : ℤ :=
  ∑ u ∈ S, (1 - A z u)

/-- Ordered red edges of `S` with both ends blue-adjacent to `z`. -/
def h2z (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (z : Fin 25) : ℤ :=
  ∑ u ∈ S, ∑ w ∈ S, A u w * (1 - A z u) * (1 - A z w)

/-! ### Entries of the matrix -/

theorem entry_nonneg {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) (i j : Fin 25) :
    0 ≤ A i j := by
  rcases h.binary i j with hb | hb <;> omega

theorem entry_le_one {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) (i j : Fin 25) :
    A i j ≤ 1 := by
  rcases h.binary i j with hb | hb <;> omega

theorem entry_sq {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) (i j : Fin 25) :
    A i j * A i j = A i j := by
  rcases h.binary i j with hb | hb <;> simp [hb]

/-! ### Splitting a sum over `univ` into `{v}`, `S` and `T` -/

theorem sum_partition (S T : Finset (Fin 25)) (v : Fin 25) (hvS : v ∉ S) (hvT : v ∉ T)
    (hdisj : Disjoint S T) (hcover : insert v (S ∪ T) = Finset.univ) (f : Fin 25 → ℤ) :
    (∑ x, f x) = f v + (∑ x ∈ S, f x) + (∑ x ∈ T, f x) := by
  have hv : v ∉ S ∪ T := by simp [hvS, hvT]
  rw [← hcover, Finset.sum_insert hv, Finset.sum_union hdisj]
  ring

/-! ### The red graph induced on `S` has maximum degree two -/

theorem dH_nonneg {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) (S : Finset (Fin 25))
    (u : Fin 25) : 0 ≤ dH A S u :=
  Finset.sum_nonneg (fun w _ => entry_nonneg h u w)

/-- Every red neighbour of `u` inside `S` is a red page of the spine `vu`, so the
red page cap on `vu` bounds `dH u` by two. -/
theorem dH_le_two {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) {S : Finset (Fin 25)}
    {v u : Fin 25} (hu : u ∈ S) (hS : ∀ x ∈ S, A v x = 1) : dH A S u ≤ 2 := by
  have hcap := h.red_cap v u (hS u hu)
  unfold common at hcap
  have hcongr : dH A S u = ∑ w ∈ S, A v w * A w u := by
    unfold dH
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [hS w hw, h.symm u w]
    ring
  rw [hcongr]
  refine le_trans ?_ hcap
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun w _ _ => mul_nonneg (entry_nonneg h v w) (entry_nonneg h w u))

/-! ### The lower bound for one page `z` -/

theorem pageSum_eq {A : Fin 25 → Fin 25 → ℤ} (hs : ∀ i j, A i j = A j i)
    (S : Finset (Fin 25)) (z : Fin 25) :
    (∑ u ∈ S, ∑ w ∈ S, contrib A z u w) =
      2 * E2 A S - 4 * (∑ u ∈ S, (1 - A z u) * dH A S u) + h2z A S z + (bS A S z) ^ 2 := by
  have hpw (u w : Fin 25) : contrib A z u w =
      2 * A u w - 2 * (1 - A z u) * A u w - 2 * (1 - A z w) * A u w +
        A u w * (1 - A z u) * (1 - A z w) + (1 - A z u) * (1 - A z w) := by
    unfold contrib
    ring
  have H1 : (∑ u ∈ S, ∑ w ∈ S, 2 * (1 - A z u) * A u w) =
      2 * ∑ u ∈ S, (1 - A z u) * dH A S u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hd : (1 - A z u) * dH A S u = ∑ w ∈ S, (1 - A z u) * A u w :=
      Finset.mul_sum S (fun w => A u w) (1 - A z u)
    rw [hd, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w _ => by ring)
  have H2 : (∑ u ∈ S, ∑ w ∈ S, 2 * (1 - A z w) * A u w) =
      2 * ∑ w ∈ S, (1 - A z w) * dH A S w := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have hd : (1 - A z w) * dH A S w = ∑ u ∈ S, (1 - A z w) * A w u :=
      Finset.mul_sum S (fun u => A w u) (1 - A z w)
    rw [hd, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [hs u w]
    ring
  have H3 : (∑ u ∈ S, ∑ w ∈ S, (1 - A z u) * (1 - A z w)) = (bS A S z) ^ 2 := by
    unfold bS
    rw [sq, Finset.sum_mul_sum]
  have H4 : (∑ u ∈ S, ∑ w ∈ S, 2 * A u w) = 2 * E2 A S := by
    unfold E2
    simp only [← Finset.mul_sum]
  have H5 : (∑ u ∈ S, ∑ w ∈ S, A u w * (1 - A z u) * (1 - A z w)) = h2z A S z := rfl
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ => hpw u w))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [H1, H2, H3, H4, H5]
  ring

theorem pageSum_lower {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) {S : Finset (Fin 25)}
    {v : Fin 25} (hS : ∀ x ∈ S, A v x = 1) (z : Fin 25) :
    2 * E2 A S - 20 + bS A S z ≤ ∑ u ∈ S, ∑ w ∈ S, contrib A z u w := by
  rw [pageSum_eq h.symm S z]
  have h4 : (∑ u ∈ S, (1 - A z u) * dH A S u) ≤ 2 * bS A S z := by
    have hp (u : Fin 25) (hu : u ∈ S) : (1 - A z u) * dH A S u ≤ (1 - A z u) * 2 :=
      mul_le_mul_of_nonneg_left (dH_le_two h hu hS) (by rcases h.binary z u with hb | hb <;> omega)
    have hs' := Finset.sum_le_sum (s := S) (fun u hu => hp u hu)
    have hr : (∑ u ∈ S, (1 - A z u) * 2) = 2 * bS A S z := by
      unfold bS
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => by ring)
    rw [hr] at hs'
    exact hs'
  have hh2 : 0 ≤ h2z A S z := by
    unfold h2z
    refine Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun w _ => ?_))
    exact mul_nonneg
      (mul_nonneg (entry_nonneg h u w) (by rcases h.binary z u with hb | hb <;> omega))
      (by rcases h.binary z w with hb | hb <;> omega)
  have hb : 0 ≤ (bS A S z) ^ 2 - 9 * bS A S z + 20 := by
    have hp : 0 ≤ (bS A S z - 4) * (bS A S z - 5) := by
      rcases le_or_gt (bS A S z) 4 with h1 | h1
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    linarith [show (bS A S z - 4) * (bS A S z - 5) = (bS A S z) ^ 2 - 9 * bS A S z + 20 by ring]
  linarith

/-! ### The total capacity of the pairs of `S` -/

theorem capSum_eq {A : Fin 25 → Fin 25 → ℤ} (hs : ∀ i j, A i j = A j i)
    {S : Finset (Fin 25)} (hcard : S.card = 13) :
    (∑ u ∈ S, ∑ w ∈ S, spineCap A S u w) = 30 * E2 A S - T3 A S - 3 * Q2 A S - 338 := by
  have hpw (u w : Fin 25) : spineCap A S u w =
      4 * A u w + dH A S u + dH A S w - cH A S u w - 2 -
        A u w * dH A S u - A u w * dH A S w - A u w * cH A S u w := by
    unfold spineCap
    ring
  have S1 : (∑ u ∈ S, ∑ w ∈ S, 4 * A u w) = 4 * E2 A S := by
    unfold E2
    simp only [← Finset.mul_sum]
  have S2 : (∑ u ∈ S, ∑ _w ∈ S, dH A S u) = 13 * E2 A S := by
    have hc (u : Fin 25) : (∑ _w ∈ S, dH A S u) = 13 * dH A S u := by
      simp [Finset.sum_const, hcard]
    rw [Finset.sum_congr rfl (fun u _ => hc u), ← Finset.mul_sum]
    rfl
  have S3 : (∑ u ∈ S, ∑ w ∈ S, dH A S w) = 13 * E2 A S := by
    have hc : (∑ u ∈ S, ∑ w ∈ S, dH A S w) = ∑ _u ∈ S, E2 A S :=
      Finset.sum_congr rfl (fun _ _ => rfl)
    rw [hc]
    simp [Finset.sum_const, hcard]
  have S4 : (∑ u ∈ S, ∑ w ∈ S, cH A S u w) = Q2 A S := by
    unfold cH Q2
    have hswap : (∑ u ∈ S, ∑ w ∈ S, ∑ x ∈ S, A u x * A x w) =
        ∑ x ∈ S, ∑ u ∈ S, ∑ w ∈ S, A u x * A x w := by
      calc (∑ u ∈ S, ∑ w ∈ S, ∑ x ∈ S, A u x * A x w)
          = ∑ u ∈ S, ∑ x ∈ S, ∑ w ∈ S, A u x * A x w :=
            Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
        _ = ∑ x ∈ S, ∑ u ∈ S, ∑ w ∈ S, A u x * A x w := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hmul : (∑ u ∈ S, ∑ w ∈ S, A u x * A x w) =
        (∑ u ∈ S, A u x) * (∑ w ∈ S, A x w) := by
      rw [Finset.sum_mul_sum]
    rw [hmul]
    have hx : (∑ u ∈ S, A u x) = dH A S x :=
      Finset.sum_congr rfl (fun u _ => hs u x)
    have hx2 : (∑ w ∈ S, A x w) = dH A S x := rfl
    rw [hx, hx2]
    ring
  have S5 : (∑ u ∈ S, ∑ _w ∈ S, (2 : ℤ)) = 338 := by
    have hc (u : Fin 25) : (∑ _w ∈ S, (2 : ℤ)) = 26 := by
      simp [Finset.sum_const, hcard]
    rw [Finset.sum_congr rfl (fun u _ => hc u)]
    simp [Finset.sum_const, hcard]
  have S6 : (∑ u ∈ S, ∑ w ∈ S, A u w * dH A S u) = Q2 A S := by
    unfold Q2
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_mul]
    change dH A S u * dH A S u = (dH A S u) ^ 2
    ring
  have S7 : (∑ u ∈ S, ∑ w ∈ S, A u w * dH A S w) = Q2 A S := by
    rw [Finset.sum_comm]
    unfold Q2
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [← Finset.sum_mul]
    have hx : (∑ u ∈ S, A u w) = dH A S w := Finset.sum_congr rfl (fun u _ => hs u w)
    rw [hx]
    ring
  have S8 : (∑ u ∈ S, ∑ w ∈ S, A u w * cH A S u w) = T3 A S := by
    unfold T3 cH
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ => ?_))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ => hpw u w))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [S1, S2, S3, S4, S5, S6, S7, S8]
  ring

theorem spineCap_diag {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) (S : Finset (Fin 25))
    (u : Fin 25) : spineCap A S u u = dH A S u - 2 := by
  have hc : cH A S u u = dH A S u := by
    unfold cH dH
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [h.symm x u, entry_sq h u x]
  unfold spineCap
  rw [h.loopless u, hc]
  ring

theorem contrib_diag {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) (z u : Fin 25) :
    contrib A z u u = 1 - A z u := by
  unfold contrib
  rw [h.loopless u]
  rcases h.binary z u with h0 | h0 <;> simp [h0]

/-! ### Page caps on the pairs of `S` -/

theorem red_cap_T {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) {S T : Finset (Fin 25)}
    {v u w : Fin 25} (hu : u ∈ S) (hw : w ∈ S) (hS : ∀ x ∈ S, A v x = 1)
    (hvS : v ∉ S) (hvT : v ∉ T) (hdisj : Disjoint S T)
    (hcover : insert v (S ∪ T) = Finset.univ) (hr : A u w = 1) :
    (∑ z ∈ T, A z u * A z w) ≤ 1 - cH A S u w := by
  have hpart := sum_partition S T v hvS hvT hdisj hcover (fun x => A u x * A x w)
  have hcap := h.red_cap u w hr
  unfold common at hcap
  have hSsum : (∑ x ∈ S, A u x * A x w) = cH A S u w := rfl
  have hTsum : (∑ x ∈ T, A u x * A x w) = ∑ z ∈ T, A z u * A z w := by
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [h.symm z u]
  have hvterm : A u v * A v w = 1 := by
    rw [h.symm u v, hS u hu, hS w hw]
    ring
  rw [hSsum, hTsum, hvterm] at hpart
  omega

theorem blue_cap_T {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) {S T : Finset (Fin 25)}
    {v u w : Fin 25} (hu : u ∈ S) (hw : w ∈ S) (hne : u ≠ w) (hb : A u w = 0)
    (hS : ∀ x ∈ S, A v x = 1) (hcard : S.card = 13)
    (hvS : v ∉ S) (hvT : v ∉ T) (hdisj : Disjoint S T)
    (hcover : insert v (S ∪ T) = Finset.univ) :
    (∑ z ∈ T, (1 - A z u) * (1 - A z w)) ≤ dH A S u + dH A S w - cH A S u w - 2 := by
  have hpart := sum_partition S T v hvS hvT hdisj hcover
    (fun x => blueAdj A u x * blueAdj A x w)
  have hcap := h.blue_cap u w hne hb
  unfold common at hcap
  have hvterm : blueAdj A u v * blueAdj A v w = 0 := by
    unfold blueAdj
    rw [if_neg (by intro he; exact hvS (he ▸ hu)), h.symm u v, hS u hu]
    ring
  have hSterm : (∑ x ∈ S, blueAdj A u x * blueAdj A x w) =
      11 - dH A S u - dH A S w + cH A S u w := by
    have hpw (x : Fin 25) (hx : x ∈ S) : blueAdj A u x * blueAdj A x w =
        (1 - A u x) * (1 - A x w) - (if x = u then (1 : ℤ) else 0) -
          (if x = w then (1 : ℤ) else 0) := by
      by_cases hxu : x = u
      · subst x
        simp [blueAdj, h.loopless u, hb, hne]
      · by_cases hxw : x = w
        · subst x
          simp [blueAdj, h.loopless w, hb, hne, Ne.symm hne]
        · simp only [blueAdj, if_neg hxu, if_neg hxw, if_neg (Ne.symm hxu)]
          ring
    have h1 : (∑ x ∈ S, blueAdj A u x * blueAdj A x w) =
        (∑ x ∈ S, (1 - A u x) * (1 - A x w)) - (∑ x ∈ S, if x = u then (1 : ℤ) else 0) -
          (∑ x ∈ S, if x = w then (1 : ℤ) else 0) := by
      rw [Finset.sum_congr rfl (fun x hx => hpw x hx)]
      simp only [Finset.sum_sub_distrib]
    rw [h1, Finset.sum_ite_eq' S u (fun _ => (1 : ℤ)), Finset.sum_ite_eq' S w (fun _ => (1 : ℤ)),
      if_pos hu, if_pos hw]
    have h2 : (∑ x ∈ S, (1 - A u x) * (1 - A x w)) = 13 - dH A S u - dH A S w + cH A S u w := by
      have hp (x : Fin 25) : (1 - A u x) * (1 - A x w) = 1 - A u x - A x w + A u x * A x w := by
        ring
      rw [Finset.sum_congr rfl (fun x _ => hp x)]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hc1 : (∑ _x ∈ S, (1 : ℤ)) = 13 := by simp [Finset.sum_const, hcard]
      have hc2 : (∑ x ∈ S, A u x) = dH A S u := rfl
      have hc3 : (∑ x ∈ S, A x w) = dH A S w := Finset.sum_congr rfl (fun x _ => h.symm x w)
      have hc4 : (∑ x ∈ S, A u x * A x w) = cH A S u w := rfl
      rw [hc1, hc2, hc3, hc4]
    rw [h2]
    ring
  have hTterm : (∑ z ∈ T, blueAdj A u z * blueAdj A z w) =
      ∑ z ∈ T, (1 - A z u) * (1 - A z w) := by
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have hzu : u ≠ z := fun he => Finset.disjoint_left.mp hdisj hu (he ▸ hz)
    have hzw : z ≠ w := fun he => Finset.disjoint_left.mp hdisj hw (he ▸ hz)
    unfold blueAdj
    rw [if_neg hzu, if_neg hzw, h.symm z u]
  rw [hvterm, hSterm, hTterm] at hpart
  omega

/-- Every off-diagonal pair of `S` contributes at most its capacity. -/
theorem contrib_sum_le_spineCap {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v u w : Fin 25} (hu : u ∈ S) (hw : w ∈ S) (hne : u ≠ w)
    (hS : ∀ x ∈ S, A v x = 1) (hcard : S.card = 13)
    (hvS : v ∉ S) (hvT : v ∉ T) (hdisj : Disjoint S T)
    (hcover : insert v (S ∪ T) = Finset.univ) :
    (∑ z ∈ T, contrib A z u w) ≤ spineCap A S u w := by
  rcases h.binary u w with hb0 | hb1
  · have hsum : (∑ z ∈ T, contrib A z u w) = ∑ z ∈ T, (1 - A z u) * (1 - A z w) := by
      refine Finset.sum_congr rfl (fun z _ => ?_)
      unfold contrib
      rw [hb0]
      ring
    rw [hsum]
    have hb := blue_cap_T h hu hw hne hb0 hS hcard hvS hvT hdisj hcover
    unfold spineCap
    rw [hb0]
    omega
  · have hsum : (∑ z ∈ T, contrib A z u w) = 2 * ∑ z ∈ T, A z u * A z w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      unfold contrib
      rw [hb1]
      ring
    rw [hsum]
    have hr := red_cap_T h hu hw hS hvS hvT hdisj hcover hb1
    unfold spineCap
    rw [hb1]
    omega

/-! ### Section 3.1 -/

/-- **Section 3.1.**  In a colouring of `K₂₅` with red page cap `2` and blue page
cap `9`, every vertex has red degree at most twelve. -/
theorem maximum_degree_le_twelve (A : Fin 25 → Fin 25 → ℤ) (h : Avoiding 2 9 A) (i : Fin 25) :
    deg A i ≤ 12 := by
  by_contra! hgt
  have h13 : 13 ≤ (redNeighbors A i).card := by
    have hc := card_redNeighbors h i
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h13
  have hS : ∀ x ∈ S, A i x = 1 := fun x hx => mem_redNeighbors.mp (hSsub hx)
  have hiS : i ∉ S := by
    intro hm
    have h0 := hS i hm
    rw [h.loopless i] at h0
    omega
  let T : Finset (Fin 25) := Finset.univ \ insert i S
  have hcover : insert i (S ∪ T) = Finset.univ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hx : x = i
    · exact Or.inl hx
    · by_cases hxS : x ∈ S
      · exact Or.inr (Or.inl hxS)
      · refine Or.inr (Or.inr ?_)
        simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and]
        simp [hx, hxS]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and] at hxT
    exact hxT (Or.inr hxS)
  have hiT : i ∉ T := by simp [T]
  have hTcard : T.card = 11 := by
    simp only [T]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_insert_of_notMem hiS, hScard]
    simp only [Finset.card_univ, Fintype.card_fin]
  -- Lower bound: the eleven pages of `T` together contribute at least `22·E2 − 220`.
  have hlow : 22 * E2 A S - 220 + (∑ z ∈ T, bS A S z) ≤
      ∑ z ∈ T, ∑ u ∈ S, ∑ w ∈ S, contrib A z u w := by
    have hz (z : Fin 25) : 2 * E2 A S - 20 + bS A S z ≤ ∑ u ∈ S, ∑ w ∈ S, contrib A z u w :=
      pageSum_lower h hS z
    have hsum := Finset.sum_le_sum (s := T) (fun z _ => hz z)
    have hlhs : (∑ z ∈ T, (2 * E2 A S - 20 + bS A S z)) =
        22 * E2 A S - 220 + ∑ z ∈ T, bS A S z := by
      rw [Finset.sum_add_distrib]
      have hc : (∑ _z ∈ T, (2 * E2 A S - 20)) = (T.card : ℤ) * (2 * E2 A S - 20) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hc, hTcard]
      push_cast
      ring
    rw [hlhs] at hsum
    exact hsum
  -- Upper bound: the same quantity is at most the total off-diagonal capacity.
  have hup : (∑ z ∈ T, ∑ u ∈ S, ∑ w ∈ S, contrib A z u w) ≤
      29 * E2 A S - T3 A S - 3 * Q2 A S - 312 + (∑ z ∈ T, bS A S z) := by
    have hswap : (∑ z ∈ T, ∑ u ∈ S, ∑ w ∈ S, contrib A z u w) =
        ∑ u ∈ S, ∑ w ∈ S, ∑ z ∈ T, contrib A z u w := by
      calc (∑ z ∈ T, ∑ u ∈ S, ∑ w ∈ S, contrib A z u w)
          = ∑ z ∈ T, ∑ w ∈ S, ∑ u ∈ S, contrib A z u w :=
            Finset.sum_congr rfl (fun z _ => Finset.sum_comm)
        _ = ∑ w ∈ S, ∑ z ∈ T, ∑ u ∈ S, contrib A z u w := Finset.sum_comm
        _ = ∑ w ∈ S, ∑ u ∈ S, ∑ z ∈ T, contrib A z u w :=
            Finset.sum_congr rfl (fun w _ => Finset.sum_comm)
        _ = ∑ u ∈ S, ∑ w ∈ S, ∑ z ∈ T, contrib A z u w := Finset.sum_comm
    have hsplit (u : Fin 25) (hu : u ∈ S) : (∑ w ∈ S, ∑ z ∈ T, contrib A z u w) =
        (∑ w ∈ S.erase u, ∑ z ∈ T, contrib A z u w) + (∑ z ∈ T, contrib A z u u) :=
      (Finset.sum_erase_add S (fun w => ∑ z ∈ T, contrib A z u w) hu).symm
    have hoff (u : Fin 25) (hu : u ∈ S) :
        (∑ w ∈ S.erase u, ∑ z ∈ T, contrib A z u w) ≤ ∑ w ∈ S.erase u, spineCap A S u w := by
      refine Finset.sum_le_sum (fun w hw => ?_)
      have hwS : w ∈ S := Finset.mem_of_mem_erase hw
      have hne : u ≠ w := (Finset.ne_of_mem_erase hw).symm
      exact contrib_sum_le_spineCap h hu hwS hne hS hScard hiS hiT hdisj hcover
    have hdiag (u : Fin 25) : (∑ z ∈ T, contrib A z u u) = ∑ z ∈ T, (1 - A z u) :=
      Finset.sum_congr rfl (fun z _ => contrib_diag h z u)
    have htot : (∑ u ∈ S, ∑ w ∈ S, ∑ z ∈ T, contrib A z u w) ≤
        (∑ u ∈ S, ∑ w ∈ S.erase u, spineCap A S u w) + (∑ z ∈ T, bS A S z) := by
      calc (∑ u ∈ S, ∑ w ∈ S, ∑ z ∈ T, contrib A z u w)
          = ∑ u ∈ S, ((∑ w ∈ S.erase u, ∑ z ∈ T, contrib A z u w) +
              (∑ z ∈ T, contrib A z u u)) :=
            Finset.sum_congr rfl (fun u hu => hsplit u hu)
        _ = (∑ u ∈ S, ∑ w ∈ S.erase u, ∑ z ∈ T, contrib A z u w) +
              (∑ u ∈ S, ∑ z ∈ T, (1 - A z u)) := by
            have hd : (∑ u ∈ S, ∑ z ∈ T, contrib A z u u) =
                ∑ u ∈ S, ∑ z ∈ T, (1 - A z u) :=
              Finset.sum_congr rfl (fun u _ => hdiag u)
            rw [Finset.sum_add_distrib, hd]
        _ ≤ (∑ u ∈ S, ∑ w ∈ S.erase u, spineCap A S u w) +
              (∑ u ∈ S, ∑ z ∈ T, (1 - A z u)) :=
            add_le_add (Finset.sum_le_sum (fun u hu => hoff u hu)) le_rfl
        _ = (∑ u ∈ S, ∑ w ∈ S.erase u, spineCap A S u w) + (∑ z ∈ T, bS A S z) := by
            rw [Finset.sum_comm]
            rfl
    have hcapdiag : (∑ u ∈ S, ∑ w ∈ S.erase u, spineCap A S u w) =
        29 * E2 A S - T3 A S - 3 * Q2 A S - 312 := by
      have hd (u : Fin 25) (hu : u ∈ S) : (∑ w ∈ S, spineCap A S u w) =
          (∑ w ∈ S.erase u, spineCap A S u w) + spineCap A S u u :=
        (Finset.sum_erase_add S (fun w => spineCap A S u w) hu).symm
      have h1 : (∑ u ∈ S, ∑ w ∈ S.erase u, spineCap A S u w) =
          (∑ u ∈ S, ∑ w ∈ S, spineCap A S u w) - (∑ u ∈ S, spineCap A S u u) := by
        have h2 : (∑ u ∈ S, ∑ w ∈ S.erase u, spineCap A S u w) =
            ∑ u ∈ S, ((∑ w ∈ S, spineCap A S u w) - spineCap A S u u) := by
          refine Finset.sum_congr rfl (fun u hu => ?_)
          rw [hd u hu]
          ring
        rw [h2, Finset.sum_sub_distrib]
      have h3 : (∑ u ∈ S, spineCap A S u u) = E2 A S - 26 := by
        have h4 : (∑ u ∈ S, spineCap A S u u) = ∑ u ∈ S, (dH A S u - 2) :=
          Finset.sum_congr rfl (fun u _ => spineCap_diag h S u)
        rw [h4, Finset.sum_sub_distrib]
        have hc : (∑ u ∈ S, dH A S u) = E2 A S := rfl
        have hc2 : (∑ _u ∈ S, (2 : ℤ)) = 26 := by simp [Finset.sum_const, hScard]
        rw [hc, hc2]
      rw [h1, capSum_eq h.symm hScard, h3]
      ring
    calc (∑ z ∈ T, ∑ u ∈ S, ∑ w ∈ S, contrib A z u w)
        = ∑ u ∈ S, ∑ w ∈ S, ∑ z ∈ T, contrib A z u w := hswap
      _ ≤ (∑ u ∈ S, ∑ w ∈ S.erase u, spineCap A S u w) + (∑ z ∈ T, bS A S z) := htot
      _ = 29 * E2 A S - T3 A S - 3 * Q2 A S - 312 + (∑ z ∈ T, bS A S z) := by
          rw [hcapdiag]
  -- `dH u ∈ {0, 1, 2}` gives `Q2 ≥ 3·E2 − 26`.
  have hQ : 9 * E2 A S - 78 ≤ 3 * Q2 A S := by
    have hpt (u : Fin 25) (hu : u ∈ S) : 3 * dH A S u - 2 ≤ (dH A S u) ^ 2 := by
      have h0 := dH_nonneg h S u
      have h2 := dH_le_two h hu hS
      have hp : 0 ≤ (dH A S u - 1) * (dH A S u - 2) := by
        rcases le_or_gt (dH A S u) 1 with h1 | h1
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      linarith [show (dH A S u - 1) * (dH A S u - 2) =
        (dH A S u) ^ 2 - 3 * dH A S u + 2 by ring]
    have hsum := Finset.sum_le_sum (s := S) (fun u hu => hpt u hu)
    have hlhs : (∑ u ∈ S, (3 * dH A S u - 2)) = 3 * E2 A S - 26 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hc : (∑ u ∈ S, dH A S u) = E2 A S := rfl
      have hc2 : (∑ _u ∈ S, (2 : ℤ)) = 26 := by simp [Finset.sum_const, hScard]
      rw [hc, hc2]
    rw [hlhs] at hsum
    change 3 * E2 A S - 26 ≤ Q2 A S at hsum
    omega
  have hT3 : 0 ≤ T3 A S := by
    unfold T3
    refine Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun w _ => Finset.sum_nonneg (fun x _ => ?_)))
    exact mul_nonneg (mul_nonneg (entry_nonneg h u w) (entry_nonneg h u x)) (entry_nonneg h x w)
  have hE2 : 0 ≤ E2 A S := by
    unfold E2
    exact Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun w _ => entry_nonneg h u w))
  omega

end LeapsInBounds.Proofs.BookRamseyDegreeTwelve
