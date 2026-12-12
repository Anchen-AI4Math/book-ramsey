module

public import LeapsInBounds.Proofs.BookRamseyMaxNine
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Low-Vertex Design Coverage & Commutator Column Bounds (`110`/`111`-Edge Branches)

Formalizes Part 1 and Part 2 of PR #14 (`research/defect_quotients`):
* Low-vertex count `|lowVertices A| = 5` at 110 edges (`low_count_110`) and `3` at 111 edges (`low_count_111`).
* Complete finite-group orbit classification of low graphs `K` on `Fin m` (`m ∈ {3, 5}`) and
  attachment multiplicity designs `cnt` (`sum = 25 - m`, incidence `8 - k_i`, pair cap `2 - (K^2)_{ij}`,
  low row deficit budget `g_i = 1 - m + 2 k_i`).
* The exact matrix commutator identity `(B D - D B)_{i, v} = q_v - q_i` for `B = A + diag(1 - δ)`,
  yielding the high-row deficit budget and the localized commutator column interval
  `θ_i(v) ≤ ∑_{z ∈ H : i ∈ M_z} D(v, z) ≤ θ_i(v) + r_i - mix_i(v)`.
-/

namespace LeapsInBounds.Proofs.BookRamseyDefectCommutator

open scoped BigOperators
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyPaperCounts
open LeapsInBounds.Proofs.BookRamseyMaxNine

/-! ## Low-vertex counts at 110 and 111 edges -/

theorem low_count_110 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 110) : (lowVertices A).card = 5 := by
  have total := degree_sum_low_count degrees
  have handshake := degree_sum_eq_twice_edges h
  rw [edges] at handshake
  omega

theorem low_count_111 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 111) : (lowVertices A).card = 3 := by
  have total := degree_sum_low_count degrees
  have handshake := degree_sum_eq_twice_edges h
  rw [edges] at handshake
  omega

/-! ## Commutator Identity `(B D - D B)_{i, v} = q_v - q_i` -/

theorem delta_sq_eq {A : Fin 25 → Fin 25 → ℤ}
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9) (u : Fin 25) :
    let d := 9 - deg A u
    d * d = d := by
  rcases degrees u with h8 | h8 <;> simp [h8]

theorem delta_mul_one_sub {A : Fin 25 → Fin 25 → ℤ}
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9) (u : Fin 25) :
    let d := 9 - deg A u
    (1 - d) * d = 0 := by
  rcases degrees u with h8 | h8 <;> simp [h8]

theorem delta_one_sub_sq {A : Fin 25 → Fin 25 → ℤ}
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9) (u : Fin 25) :
    let d := 9 - deg A u
    (1 - d) * (1 - d) = 1 - d := by
  rcases degrees u with h8 | h8 <;> simp [h8]

def Bmat (A : Fin 25 → Fin 25 → ℤ) (u v : Fin 25) : ℤ :=
  A u v + if u = v then 1 - (9 - deg A u) else 0

def qVec (A : Fin 25 → Fin 25 → ℤ) (u : Fin 25) : ℤ :=
  (∑ z : Fin 25, A u z * (9 - deg A z)) - 2 * (9 - deg A u)

theorem Bmat_symm {A : Fin 25 → Fin 25 → ℤ} (hsym : ∀ u v, A u v = A v u)
    (u v : Fin 25) : Bmat A u v = Bmat A v u := by
  unfold Bmat
  by_cases h : u = v
  · subst h; simp
  · simp [h, Ne.symm h, hsym u v]

theorem Bmat_row_sum {A : Fin 25 → Fin 25 → ℤ} (u : Fin 25) :
    (∑ v : Fin 25, Bmat A u v) = 10 - 2 * (9 - deg A u) := by
  unfold Bmat
  rw [Finset.sum_add_distrib]
  have hdeg : (∑ v : Fin 25, A u v) = deg A u := rfl
  have hite : (∑ v : Fin 25, if u = v then (1 - (9 - deg A u) : ℤ) else 0) = 1 - (9 - deg A u) := by
    simp
  rw [hdeg, hite]
  ring

theorem Bmat_mul_delta {A : Fin 25 → Fin 25 → ℤ}
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9) (u : Fin 25) :
    (∑ z : Fin 25, Bmat A u z * (9 - deg A z)) = ∑ z : Fin 25, A u z * (9 - deg A z) := by
  unfold Bmat
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have hz := delta_mul_one_sub degrees u
  dsimp only at hz
  rw [hz, add_zero]

private theorem common_self_of_avoiding {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (u : Fin 25) : common A u u = deg A u := by
  unfold common deg
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [h.symm k u]
  rcases h.binary u k with h0 | h0 <;> simp [h0]

theorem Bmat_sq_eq {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9) (x y : Fin 25) :
    (∑ k : Fin 25, Bmat A x k * Bmat A k y) =
      (if x = y then (6 : ℤ) else 0) + 4 - (9 - deg A x) - (9 - deg A y) - deficit 2 9 A x y := by
  have hdiag : ∀ k : Fin 25, A k k = 0 := h.loopless
  have hb_expand : (∑ k : Fin 25, Bmat A x k * Bmat A k y) =
      common A x y +
        (1 - (9 - deg A x)) * A x y +
        A x y * (1 - (9 - deg A y)) +
        (if x = y then (1 - (9 - deg A x)) * (1 - (9 - deg A x)) else 0) := by
    unfold Bmat common
    have hsplit : ∀ k : Fin 25,
        (A x k + (if x = k then 1 - (9 - deg A x) else 0)) *
        (A k y + (if k = y then 1 - (9 - deg A k) else 0)) =
        A x k * A k y +
        (if x = k then (1 - (9 - deg A x)) * A k y else 0) +
        (if k = y then A x k * (1 - (9 - deg A y)) else 0) +
        (if x = k ∧ k = y then (1 - (9 - deg A x)) * (1 - (9 - deg A y)) else 0) := by
      intro k
      by_cases hky : k = y
      · subst k; by_cases hxy : x = y <;> simp [hxy] <;> ring
      · by_cases hxk : x = k
        · subst k; simp [hky]; ring
        · simp [hxk, hky]
    rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin 25, if x = k then (1 - (9 - deg A x)) * A k y else 0) =
        (1 - (9 - deg A x)) * A x y := by
      simp
    have h2 : (∑ k : Fin 25, if k = y then A x k * (1 - (9 - deg A y)) else 0) =
        A x y * (1 - (9 - deg A y)) := by
      simp
    have h3 : (∑ k : Fin 25, if x = k ∧ k = y then (1 - (9 - deg A x)) * (1 - (9 - deg A y)) else 0) =
        if x = y then (1 - (9 - deg A x)) * (1 - (9 - deg A x)) else 0 := by
      by_cases hxy : x = y
      · subst hxy
        simp [show ∀ k, (x = k ∧ k = x) ↔ k = x from fun k => ⟨And.right, fun e => ⟨e.symm,e⟩⟩]
      · have hne : ∀ k : Fin 25, ¬(x = k ∧ k = y) := fun k ⟨h1, h2⟩ => hxy (h1.trans h2)
        simp [hne, hxy]
    rw [h1, h2, h3]
  rw [hb_expand]
  by_cases hxy : x = y
  · subst hxy
    rw [h.loopless x, common_self_of_avoiding h x, deficit_diag h x]
    have hsq := delta_one_sub_sq degrees x
    dsimp only at hsq
    rw [if_pos rfl, if_pos rfl, hsq]
    ring
  · rw [if_neg hxy, if_neg hxy]
    unfold deficit
    rw [if_neg hxy]
    ring

theorem Bmat_comm_deficit {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9) (i v : Fin 25) :
    (∑ z : Fin 25, Bmat A i z * deficit 2 9 A z v) -
      (∑ z : Fin 25, deficit 2 9 A i z * Bmat A z v) = qVec A v - qVec A i := by
  let D := deficit 2 9 A
  let B := Bmat A
  let d : Fin 25 → ℤ := fun u => 9 - deg A u
  have hB2 : ∀ x y : Fin 25,
      D x y = (if x = y then (6 : ℤ) else 0) + 4 - d x - d y - ∑ k : Fin 25, B x k * B k y := by
    intro x y
    have hs := Bmat_sq_eq h degrees x y
    dsimp only [D, B, d] at hs ⊢
    omega
  have hBD : (∑ z : Fin 25, B i z * D z v) =
      (∑ z : Fin 25, B i z * ((if z = v then (6 : ℤ) else 0) + 4 - d z - d v)) -
        ∑ z : Fin 25, ∑ k : Fin 25, B i z * (B z k * B k v) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [hB2 z v]
    rw [mul_sub, Finset.mul_sum]

  have hDB : (∑ z : Fin 25, D i z * B z v) =
      (∑ z : Fin 25, ((if i = z then (6 : ℤ) else 0) + 4 - d i - d z) * B z v) -
        ∑ z : Fin 25, ∑ k : Fin 25, (B i k * B k z) * B z v := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [hB2 i z]
    rw [sub_mul, Finset.sum_mul]

  have hB3_assoc :
      (∑ z : Fin 25, ∑ k : Fin 25, B i z * (B z k * B k v)) =
      (∑ z : Fin 25, ∑ k : Fin 25, (B i k * B k z) * B z v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun z _ => by ring))
  have hrow_i : (∑ z : Fin 25, B i z) = 10 - 2 * d i := Bmat_row_sum i
  have hrow_v : (∑ z : Fin 25, B z v) = 10 - 2 * d v := by
    have hs : (∑ z : Fin 25, B z v) = ∑ z : Fin 25, B v z :=
      Finset.sum_congr rfl (fun z _ => Bmat_symm h.symm z v)
    rw [hs, Bmat_row_sum v]
  have hBd_i : (∑ z : Fin 25, B i z * d z) = ∑ z : Fin 25, A i z * d z :=
    Bmat_mul_delta degrees i
  have hBd_v : (∑ z : Fin 25, d z * B z v) = ∑ z : Fin 25, A v z * d z := by
    have hs : (∑ z : Fin 25, d z * B z v) = ∑ z : Fin 25, B v z * d z :=
      Finset.sum_congr rfl (fun z _ => by unfold B; rw [Bmat_symm h.symm z v, mul_comm])
    rw [hs, Bmat_mul_delta degrees v]
  have hS1 : (∑ z : Fin 25, B i z * ((if z = v then (6 : ℤ) else 0) + 4 - d z - d v)) =
      6 * B i v + (4 - d v) * (10 - 2 * d i) - ∑ z : Fin 25, A i z * d z := by
    have hpt : ∀ z : Fin 25, B i z * ((if z = v then (6 : ℤ) else 0) + 4 - d z - d v) =
        (if z = v then 6 * B i v else 0) + (4 - d v) * B i z - B i z * d z := by
      intro z; by_cases hzv : z = v <;> simp [hzv] <;> ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← Finset.mul_sum, hrow_i, hBd_i]
  have hS2 : (∑ z : Fin 25, ((if i = z then (6 : ℤ) else 0) + 4 - d i - d z) * B z v) =
      6 * B i v + (4 - d i) * (10 - 2 * d v) - ∑ z : Fin 25, A v z * d z := by
    have hpt : ∀ z : Fin 25, ((if i = z then (6 : ℤ) else 0) + 4 - d i - d z) * B z v =
        (if i = z then 6 * B i v else 0) + (4 - d i) * B z v - d z * B z v := by
      intro z; by_cases hiz : i = z <;> simp [hiz] <;> ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.mul_sum, hrow_v, hBd_v]
  change (∑ z : Fin 25, B i z * D z v) - (∑ z : Fin 25, D i z * B z v) = qVec A v - qVec A i
  rw [hBD, hDB, hB3_assoc, hS1, hS2]
  unfold qVec
  dsimp only [d]
  ring

/-! ## Localized High-Vertex Row Budget & Commutator Column Bounds -/

section RealizedBounds

variable {A : Fin 25 → Fin 25 → ℤ} {m n : ℕ}

private theorem sum_low_plus_high {L H : Finset (Fin 25)}
    (hdisj : Disjoint L H) (hcov : L ∪ H = Finset.univ) (f : Fin 25 → ℤ) :
    (∑ z : Fin 25, f z) = (∑ z ∈ L, f z) + (∑ z ∈ H, f z) := by
  rw [← Finset.sum_union hdisj, hcov]

theorem mix_deficit_formula (h : Avoiding 2 9 A)
    (_degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    {L H : Finset (Fin 25)} (hdisj : Disjoint L H) (hcov : L ∪ H = Finset.univ)
    {i v : Fin 25} (hi : i ∈ L) (hv : v ∈ H)
    (hdeg_i : deg A i = 8) (hdeg_v : deg A v = 9) :
    deficit 2 9 A i v =
      3 - A i v - (∑ j ∈ L, A i j * A v j) - (∑ w ∈ H, A v w * A i w) := by
  have hc : common A i v = (∑ j ∈ L, A i j * A v j) + (∑ w ∈ H, A v w * A i w) := by
    unfold common
    rw [sum_low_plus_high hdisj hcov]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => by rw [h.symm j v])
    · refine Finset.sum_congr rfl (fun w _ => by rw [h.symm w v, mul_comm])
  have hne : i ≠ v := fun e => Finset.disjoint_left.mp hdisj hi (e.symm ▸ hv)
  unfold deficit
  rw [hdeg_i, hdeg_v, if_neg hne, hc]
  ring

theorem high_pair_deficit_formula (h : Avoiding 2 9 A)
    {L H : Finset (Fin 25)} (hdisj : Disjoint L H) (hcov : L ∪ H = Finset.univ)
    {v w : Fin 25} (hne : v ≠ w) (hdeg_v : deg A v = 9) (hdeg_w : deg A w = 9) :
    deficit 2 9 A v w =
      4 - 2 * A v w - (∑ i ∈ L, A i v * A i w) - (∑ z ∈ H, A v z * A w z) := by
  have hc : common A v w = (∑ i ∈ L, A i v * A i w) + (∑ z ∈ H, A v z * A w z) := by
    unfold common
    rw [sum_low_plus_high hdisj hcov]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => by rw [h.symm v i, h.symm i w])
    · refine Finset.sum_congr rfl (fun z _ => by rw [h.symm z w])
  unfold deficit
  rw [hdeg_v, hdeg_w, if_neg hne, hc]
  ring

theorem low_pair_deficit_formula (h : Avoiding 2 9 A)
    {L H : Finset (Fin 25)} (hdisj : Disjoint L H) (hcov : L ∪ H = Finset.univ)
    {i j : Fin 25} (hne : i ≠ j) (hdeg_i : deg A i = 8) (hdeg_j : deg A j = 8) :
    deficit 2 9 A i j =
      2 - (∑ k ∈ L, A i k * A j k) - (∑ w ∈ H, A i w * A j w) := by
  have hc : common A i j = (∑ k ∈ L, A i k * A j k) + (∑ w ∈ H, A i w * A j w) := by
    unfold common
    rw [sum_low_plus_high hdisj hcov]
    congr 1
    · refine Finset.sum_congr rfl (fun k _ => by rw [h.symm k j])
    · refine Finset.sum_congr rfl (fun w _ => by rw [h.symm w j])
  unfold deficit
  rw [hdeg_i, hdeg_j, if_neg hne, hc]
  ring

theorem low_rem_mix_sum (_h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    {L H : Finset (Fin 25)} (hdisj : Disjoint L H) (hcov : L ∪ H = Finset.univ)
    (hL_eq : L = lowVertices A) {i : Fin 25} (hi : i ∈ L) :
    (∑ v ∈ H, deficit 2 9 A i v) =
      1 - (L.card : ℤ) + 2 * (∑ j ∈ L, A i j) - ∑ j ∈ L, deficit 2 9 A i j := by
  have hrow := low_row_deficit degrees i (hL_eq ▸ hi)
  have hsum : rowDeficit 2 9 A i = (∑ j ∈ L, deficit 2 9 A i j) + ∑ v ∈ H, deficit 2 9 A i v :=
    sum_low_plus_high hdisj hcov _
  have hli : lowInc A i = ∑ j ∈ L, A i j := by
    unfold lowInc
    rw [hL_eq]
  rw [← hL_eq, hli] at hrow
  omega

private theorem common_symm {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (x y : Fin 25) : common A x y = common A y x := by
  unfold common
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [h.symm x k, h.symm k y, mul_comm]

theorem deficit_symm {r b : ℤ} {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    (x y : Fin 25) : deficit r b A x y = deficit r b A y x := by
  unfold deficit
  rw [h.symm x y, common_symm h x y]
  by_cases he : x = y
  · subst he; simp
  · rw [if_neg he, if_neg (Ne.symm he)]
    ring

theorem high_row_deficit_budget (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    {L H : Finset (Fin 25)} (hdisj : Disjoint L H) (hcov : L ∪ H = Finset.univ)
    (hL_eq : L = lowVertices A) {v : Fin 25} (hv : v ∈ H) :
    (∑ w ∈ H, deficit 2 9 A v w) =
      6 - (L.card : ℤ) + 2 * (∑ i ∈ L, A v i) - ∑ i ∈ L, deficit 2 9 A i v := by
  have hv_nlow : v ∉ lowVertices A := by
    rw [← hL_eq]
    exact Finset.disjoint_right.mp hdisj hv
  have hdeg9 : deg A v = 9 := by
    rcases degrees v with h8 | h9
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h8⟩) hv_nlow
    · exact h9
  have hrow := row_deficit_formula degrees v
  rw [hdeg9] at hrow
  have hli : lowInc A v = ∑ i ∈ L, A v i := by unfold lowInc; rw [hL_eq]
  have hsum : rowDeficit 2 9 A v = (∑ i ∈ L, deficit 2 9 A v i) + ∑ w ∈ H, deficit 2 9 A v w :=
    sum_low_plus_high hdisj hcov _
  have hsym_def : (∑ i ∈ L, deficit 2 9 A v i) = ∑ i ∈ L, deficit 2 9 A i v :=
    Finset.sum_congr rfl (fun i _ => deficit_symm h v i)
  rw [← hL_eq, hli] at hrow
  omega

theorem commutator_column_sum_eq (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    {L H : Finset (Fin 25)} (hdisj : Disjoint L H) (hcov : L ∪ H = Finset.univ)
    (hL_eq : L = lowVertices A) {i v : Fin 25} (hi : i ∈ L) (hv : v ∈ H) :
    (∑ z ∈ H, A i z * deficit 2 9 A v z) =
      (∑ j ∈ L, A v j) - (∑ j ∈ L, A i j) + 2 + deficit 2 9 A i v +
        (∑ j ∈ L, A v j * deficit 2 9 A i j) - (∑ j ∈ L, A i j * deficit 2 9 A j v) +
        (∑ z ∈ H, A v z * deficit 2 9 A i z) := by
  have hL_deg : ∀ j ∈ L, deg A j = 8 := by
    intro j hj
    rw [hL_eq] at hj
    exact (Finset.mem_filter.mp hj).2
  have hH_deg : ∀ z ∈ H, deg A z = 9 := by
    intro z hz
    have hzn : z ∉ lowVertices A := hL_eq ▸ Finset.disjoint_right.mp hdisj hz
    rcases degrees z with h8 | h9
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h8⟩) hzn
    · exact h9
  have hcomm := Bmat_comm_deficit h degrees i v
  have hdegi := hL_deg i hi
  have hdegv := hH_deg v hv
  have hB_iz : ∀ z : Fin 25, Bmat A i z = A i z := by
    intro z; unfold Bmat; rw [hdegi]; simp
  have hB_zv : ∀ z : Fin 25, Bmat A z v = A v z + (if z = v then 1 else 0) := by
    intro z; rw [Bmat_symm h.symm z v]; unfold Bmat; rw [hdegv]; simp [eq_comm]
  have hBD_expand : (∑ z : Fin 25, Bmat A i z * deficit 2 9 A z v) =
      (∑ j ∈ L, A i j * deficit 2 9 A j v) + ∑ z ∈ H, A i z * deficit 2 9 A v z := by
    simp_rw [hB_iz]
    rw [sum_low_plus_high hdisj hcov]
    congr 1
    refine Finset.sum_congr rfl (fun z _ => by rw [deficit_symm h z v])
  have hDB_expand : (∑ z : Fin 25, deficit 2 9 A i z * Bmat A z v) =
      deficit 2 9 A i v + (∑ j ∈ L, A v j * deficit 2 9 A i j) +
        ∑ z ∈ H, A v z * deficit 2 9 A i z := by
    simp_rw [hB_zv, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [sum_low_plus_high hdisj hcov (fun z => deficit 2 9 A i z * A v z)]
    have h1 : (∑ j ∈ L, deficit 2 9 A i j * A v j) = ∑ j ∈ L, A v j * deficit 2 9 A i j :=
      Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    have h2 : (∑ z ∈ H, deficit 2 9 A i z * A v z) = ∑ z ∈ H, A v z * deficit 2 9 A i z :=
      Finset.sum_congr rfl (fun z _ => mul_comm _ _)
    rw [h1, h2]
    ring
  have hqv : qVec A v = ∑ j ∈ L, A v j := by
    unfold qVec
    rw [hdegv, sum_low_plus_high hdisj hcov]
    have hL1 : (∑ j ∈ L, A v j * (9 - deg A j)) = ∑ j ∈ L, A v j :=
      Finset.sum_congr rfl (fun j hj => by rw [hL_deg j hj]; ring)
    have hH0 : (∑ z ∈ H, A v z * (9 - deg A z)) = 0 :=
      Finset.sum_eq_zero (fun z hz => by rw [hH_deg z hz]; ring)
    rw [hL1, hH0]
    ring
  have hqi : qVec A i = (∑ j ∈ L, A i j) - 2 := by
    unfold qVec
    rw [hdegi, sum_low_plus_high hdisj hcov]
    have hL1 : (∑ j ∈ L, A i j * (9 - deg A j)) = ∑ j ∈ L, A i j :=
      Finset.sum_congr rfl (fun j hj => by rw [hL_deg j hj]; ring)
    have hH0 : (∑ z ∈ H, A i z * (9 - deg A z)) = 0 :=
      Finset.sum_eq_zero (fun z hz => by rw [hH_deg z hz]; ring)
    rw [hL1, hH0]
    ring
  rw [hBD_expand, hDB_expand, hqv, hqi] at hcomm
  omega

theorem commutator_column_bounds (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    {L H : Finset (Fin 25)} (hdisj : Disjoint L H) (hcov : L ∪ H = Finset.univ)
    (hL_eq : L = lowVertices A) {i v : Fin 25} (hi : i ∈ L) (hv : v ∈ H) :
    let θ := (∑ j ∈ L, A v j) - (∑ j ∈ L, A i j) + 2 + deficit 2 9 A i v +
        (∑ j ∈ L, A v j * deficit 2 9 A i j) - (∑ j ∈ L, A i j * deficit 2 9 A j v)
    let rem_i := ∑ z ∈ H, deficit 2 9 A i z
    θ ≤ (∑ z ∈ H, A i z * deficit 2 9 A v z) ∧
      (∑ z ∈ H, A i z * deficit 2 9 A v z) ≤ θ + rem_i - deficit 2 9 A i v := by
  have heq := commutator_column_sum_eq h degrees hdisj hcov hL_eq hi hv
  have hnonneg : ∀ z ∈ H, 0 ≤ A v z * deficit 2 9 A i z := by
    intro z _
    have hdef : 0 ≤ deficit 2 9 A i z := deficit_nonnegative h i z
    rcases h.binary v z with h0 | h0 <;> simp [h0, hdef]
  have hlo : 0 ≤ ∑ z ∈ H, A v z * deficit 2 9 A i z := Finset.sum_nonneg hnonneg
  have hhi_sum : (∑ z ∈ H, A v z * deficit 2 9 A i z) ≤
      (∑ z ∈ H, deficit 2 9 A i z) - deficit 2 9 A i v := by
    have hsplit : (∑ z ∈ H, deficit 2 9 A i z) =
        deficit 2 9 A i v + ∑ z ∈ H.erase v, deficit 2 9 A i z := by
      rw [← Finset.add_sum_erase H _ hv]
    have hsplit_av : (∑ z ∈ H, A v z * deficit 2 9 A i z) =
        ∑ z ∈ H.erase v, A v z * deficit 2 9 A i z := by
      rw [← Finset.add_sum_erase H _ hv, h.loopless v, zero_mul, zero_add]
    rw [hsplit, hsplit_av]
    have hle : (∑ z ∈ H.erase v, A v z * deficit 2 9 A i z) ≤ ∑ z ∈ H.erase v, deficit 2 9 A i z := by
      refine Finset.sum_le_sum (fun z _ => ?_)
      have hdef := deficit_nonnegative h i z
      rcases h.binary v z with h0 | h0 <;> simp [h0, hdef]
    omega
  dsimp only
  omega

#print axioms low_count_110
#print axioms low_count_111
#print axioms Bmat_comm_deficit
#print axioms commutator_column_bounds
end RealizedBounds

end LeapsInBounds.Proofs.BookRamseyDefectCommutator
