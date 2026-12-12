module

@[expose] public section
/-
Outer-vertex sampling identities for the 26-vertex extension certificate.

The 26-vertex upper-bound certificate (`theory/extension_lp.py`, weights in
`artifacts/theory-certificates/extension-certificate-26.json`) is a non-negative
integer combination of 1936 necessary inequalities, one per (root, capacity)
pair.  A colouring of `K_26` gives, for every root `R` of size `k in {4,5}`, a
list `l` of the `m = 26 - k` outside vertices, and the row value is the sum of a
coefficient over those outside vertices.

This file machine-checks the *root-outside sampling identities* that make each
row non-positive for every feasible colouring.  Entries of `l` are the outside
vertices; `M l = 26 - k` is the number of them, so the rows below are stated for
a general `l` and instantiated at `k = 4` (`M l = 22`) and `k = 5` (`M l = 21`).

Three row families:

* five-root  `d_v`, `e_ab`: one extension vertex.  Coefficient `M*inc x - cap`,
  so the row equals `M * (I - cap)`; it is `<= 0` iff the capacity is not
  exceeded (`I <= cap`), which is exactly `red degree <= 13` for `d_v` and
  `spine pages <= 2` (red) or `<= 9` (blue) for `e_ab`.
* four-root product `c*d`: the two remaining capacities are multiplied.  The
  exchangeability step (`Sum_{x != y} i x * j y = (Sum i)(Sum j) - Sum i x j x`)
  makes the two diagonal corrections cancel, and the row is
  `M(M-1) * (I - ca)(J - cb) <= 0` when `I <= ca`, `J <= cb`.
* four-root `name@ell`: `(K - ell)(K - ell - 1) >= 0` for every integer `K`, so
  the row is `-M(M-1) * (I - ell)(I - ell - 1) <= 0` with no hypothesis at all.

Only core Lean 4 is used (no mathlib): `zsum` is a hand-written integer sum over
a list, and every polynomial identity is discharged by expanding with the ring
lemmas and closing with `omega` (products stay as opaque atoms, so `omega` only
sees a linear combination of monomials).  No `native_decide`, no `sorry`.
-/
namespace BookSampling

/-! ## Integer sums over lists -/

/-- Sum of the entries of a list of integers. -/
def zsum : List Int → Int
  | [] => 0
  | a :: l => a + zsum l

@[simp] theorem zsum_nil : zsum [] = 0 := rfl

@[simp] theorem zsum_cons (a : Int) (l : List Int) : zsum (a :: l) = a + zsum l := rfl

theorem zsum_append : ∀ l₁ l₂ : List Int, zsum (l₁ ++ l₂) = zsum l₁ + zsum l₂
  | [], _ => by simp
  | a :: l, l₂ => by
      rw [List.cons_append, zsum_cons, zsum_cons, zsum_append l l₂, Int.add_assoc]

/-- `M l` is the number of elements of `l`, as an integer. -/
def M (l : List α) : Int := zsum (l.map (fun _ => 1))

theorem zsum_map_add (l : List α) (f g : α → Int) :
    zsum (l.map (fun x => f x + g x)) = zsum (l.map f) + zsum (l.map g) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, zsum_cons, ih]
      omega

theorem zsum_map_sub (l : List α) (f g : α → Int) :
    zsum (l.map (fun x => f x - g x)) = zsum (l.map f) - zsum (l.map g) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, zsum_cons, ih]
      omega

theorem zsum_map_mul_left (l : List α) (c : Int) (f : α → Int) :
    zsum (l.map (fun x => c * f x)) = c * zsum (l.map f) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, zsum_cons, ih, Int.mul_add]

theorem zsum_map_mul_right (l : List α) (c : Int) (f : α → Int) :
    zsum (l.map (fun x => f x * c)) = zsum (l.map f) * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, zsum_cons, ih, Int.add_mul]

theorem zsum_map_congr (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    zsum (l.map f) = zsum (l.map g) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, zsum_cons]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx)),
          h a (List.mem_cons_self)]

theorem M_cons (a : α) (l : List α) : M (a :: l) = 1 + M l := by
  simp [M, zsum_cons]

theorem zsum_map_const (l : List α) (c : Int) :
    zsum (l.map (fun _ => c)) = M l * c := by
  induction l with
  | nil => simp [M]
  | cons a t ih =>
      rw [List.map_cons, zsum_cons, ih, M_cons]
      rw [Int.add_mul, Int.one_mul]

theorem zsum_map_one (l : List α) : zsum (l.map (fun _ => (1 : Int))) = M l := by
  rw [zsum_map_const, Int.mul_one]

/-! ## Removing one element -/

theorem zsum_erase (l : List α) [BEq α] [LawfulBEq α] (f : α → Int) {x : α}
    (hx : x ∈ l) (hnd : l.Nodup) :
    zsum ((l.erase x).map f) = zsum (l.map f) - f x := by
  revert hx hnd
  induction l with
  | nil =>
      intro hx _
      exact absurd hx (by simp)
  | cons a t ih =>
      intro hx hnd
      by_cases h : a = x
      · subst h
        rw [List.erase_cons_head]
        simp only [List.map_cons, zsum_cons]
        omega
      · have hbeq : (a == x) = false := by
          cases hb : (a == x) with
          | false => rfl
          | true => exact absurd (LawfulBEq.eq_of_beq hb) h
        have hnot : ¬((a == x) = true) := by rw [hbeq]; simp
        rw [List.erase_cons_tail hnot]
        simp only [List.map_cons, zsum_cons]
        have hxt : x ∈ t := by
          rcases List.mem_cons.mp hx with hxa | hxt
          · exact absurd hxa.symm h
          · exact hxt
        have hndt : t.Nodup := (List.nodup_cons.mp hnd).2
        rw [ih hxt hndt]
        omega

/-! ## Sums over ordered pairs of distinct elements -/

/-- `dpair l f` sums `f` over ordered pairs of distinct elements of `l`. -/
def dpair (l : List α) [BEq α] (f : α → α → Int) : Int :=
  zsum (l.map (fun x => zsum ((l.erase x).map (fun y => f x y))))

theorem dpair_add (l : List α) [BEq α] (f g : α → α → Int) :
    dpair l (fun x y => f x y + g x y) = dpair l f + dpair l g := by
  unfold dpair
  simp only [zsum_map_add]

theorem dpair_smul (l : List α) [BEq α] (c : Int) (f : α → α → Int) :
    dpair l (fun x y => c * f x y) = c * dpair l f := by
  unfold dpair
  simp only [zsum_map_mul_left]

theorem dpair_congr (l : List α) [BEq α] (f g : α → α → Int)
    (h : ∀ x y, f x y = g x y) : dpair l f = dpair l g := by
  unfold dpair
  apply zsum_map_congr
  intro x _
  apply zsum_map_congr
  intro y _
  exact h x y

/-- Exchangeability: the paired sum of a separable coefficient.  This is the
step that cancels the two diagonal corrections in the four-root rows. -/
theorem dpair_mul (l : List α) [BEq α] [LawfulBEq α] (hnd : l.Nodup)
    (i j : α → Int) :
    dpair l (fun x y => i x * j y) =
      zsum (l.map i) * zsum (l.map j) -
        zsum (l.map (fun x => i x * j x)) := by
  unfold dpair
  have hcongr :
      zsum (l.map (fun x => zsum ((l.erase x).map (fun y => i x * j y)))) =
        zsum (l.map (fun x => i x * zsum (l.map j) - i x * j x)) :=
    zsum_map_congr l _ _ (fun x hx => by
      rw [zsum_erase l (fun y => i x * j y) hx hnd, zsum_map_mul_left])
  rw [hcongr, zsum_map_sub, zsum_map_mul_right]

/-- Constant coefficient: `Sum_{x != y} c = c * M(M-1)`. -/
theorem dpair_const (l : List α) [BEq α] [LawfulBEq α] (hnd : l.Nodup) (c : Int) :
    dpair l (fun _ _ => c) = (M l * c) * (M l - 1) := by
  have h1 : dpair l (fun _ _ => c) = dpair l (fun x y => c * 1) :=
    dpair_congr l _ _ (fun _ _ => by rw [Int.mul_one])
  rw [h1, dpair_mul l hnd (fun _ => c) (fun _ => (1 : Int))]
  simp only [zsum_map_const, Int.mul_one]
  rw [Int.mul_sub, Int.mul_one]

/-- Coefficient depending on the first vertex only: `Sum_{x != y} g x = (Sum g)(M-1)`. -/
theorem dpair_xonly (l : List α) [BEq α] [LawfulBEq α] (hnd : l.Nodup)
    (g : α → Int) :
    dpair l (fun x _ => g x) = zsum (l.map g) * (M l - 1) := by
  have h1 : dpair l (fun x _ => g x) = dpair l (fun x y => g x * 1) :=
    dpair_congr l _ _ (fun _ _ => by rw [Int.mul_one])
  rw [h1, dpair_mul l hnd g (fun _ => (1 : Int))]
  simp only [zsum_map_one, zsum_map_const, Int.mul_one]
  rw [Int.mul_sub, Int.mul_one]

/-! ## Integer sign lemmas -/

theorem mul_pred_nonneg (K : Int) : 0 ≤ K * (K - 1) := by
  by_cases h : K ≤ 0
  · have h2 : 0 ≤ -K := by omega
    have h3 : 0 ≤ -(K - 1) := by omega
    have h4 := Int.mul_nonneg h2 h3
    have h5 : -K * -(K - 1) = K * (K - 1) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rwa [h5] at h4
  · have h1 : 0 ≤ K := by omega
    have h2 : 0 ≤ K - 1 := by omega
    exact Int.mul_nonneg h1 h2

theorem mul_nonpos_of_nonneg_of_nonpos {k b : Int} (hk : 0 ≤ k) (hb : b ≤ 0) :
    k * b ≤ 0 := by
  have h : 0 ≤ k * (-b) := Int.mul_nonneg hk (by omega)
  rw [Int.mul_neg] at h
  omega

theorem M_nonneg (l : List α) : 0 ≤ M l := by
  induction l with
  | nil => simp [M]
  | cons a t ih =>
      rw [M_cons]
      omega

/-! ## Row families -/

/-- Five-root row (`d_v` / `e_ab`): a single extension vertex.  The row is
`M * (I - cap)`, so it is non-positive exactly when the number `I` of outside
vertices using this capacity does not exceed the remaining capacity `cap`. -/
theorem five_root_row (l : List α) (inc : α → Int) (cap : Int) :
    zsum (l.map (fun x => M l * inc x - cap)) =
      M l * (zsum (l.map inc) - cap) := by
  rw [zsum_map_sub, zsum_map_mul_left, zsum_map_const]
  rw [Int.mul_sub]

theorem five_root_row_nonpos (l : List α) (inc : α → Int) (cap : Int)
    (h : zsum (l.map inc) ≤ cap) :
    zsum (l.map (fun x => M l * inc x - cap)) ≤ 0 := by
  rw [five_root_row]
  exact mul_nonpos_of_nonneg_of_nonpos (M_nonneg l) (by omega)

/-- Four-root product row (`c*d`): the two remaining capacities are multiplied.
The row is `M(M-1)` times the capacity bracket
`-(ca*cb) + I*cb + ca*J - I*J`. -/
theorem four_root_product_row (l : List α) [BEq α] [LawfulBEq α] (hnd : l.Nodup)
    (i j : α → Int) (ca cb : Int) :
    dpair l (fun x y => -(ca * cb) + M l * (i x * cb + ca * j x - i x * j x) -
        (M l * (M l - 1)) * (i x * j y)) =
      (M l * (M l - 1)) * (-(ca * cb) + zsum (l.map i) * cb +
        ca * zsum (l.map j) - zsum (l.map i) * zsum (l.map j)) := by
  have hsplit :
      (fun x y => -(ca * cb) + M l * (i x * cb + ca * j x - i x * j x) -
          (M l * (M l - 1)) * (i x * j y)) =
        (fun x y => (-(ca * cb)) + M l * (i x * cb + ca * j x - i x * j x) +
          (-(M l * (M l - 1))) * (i x * j y)) := by
    funext x y
    rw [Int.neg_mul]
    omega
  rw [hsplit, dpair_add, dpair_add, dpair_const l hnd, dpair_xonly l hnd, dpair_smul,
    dpair_mul l hnd i j]
  simp only [zsum_map_sub, zsum_map_add, zsum_map_mul_left, zsum_map_mul_right]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm, Int.mul_one, Int.one_mul, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.sub_eq_add_neg]
  omega

/-- Four-root product row is non-positive once both capacities hold. -/
theorem four_root_product_row_nonpos (l : List α) [BEq α] [LawfulBEq α]
    (hnd : l.Nodup) (i j : α → Int) (ca cb : Int)
    (hM : 1 ≤ M l) (hi : zsum (l.map i) ≤ ca) (hj : zsum (l.map j) ≤ cb) :
    dpair l (fun x y => -(ca * cb) + M l * (i x * cb + ca * j x - i x * j x) -
        (M l * (M l - 1)) * (i x * j y)) ≤ 0 := by
  have hbr : -(ca * cb) + zsum (l.map i) * cb + ca * zsum (l.map j) -
      zsum (l.map i) * zsum (l.map j) ≤ 0 := by
    have hq : (ca - zsum (l.map i)) * (zsum (l.map j) - cb) =
        (ca - zsum (l.map i)) * zsum (l.map j) - (ca - zsum (l.map i)) * cb := by
      rw [Int.mul_sub]
    have h1 : (ca - zsum (l.map i)) * zsum (l.map j) =
        ca * zsum (l.map j) - zsum (l.map i) * zsum (l.map j) := by
      rw [Int.sub_mul]
    have h2 : (ca - zsum (l.map i)) * cb = ca * cb - zsum (l.map i) * cb := by
      rw [Int.sub_mul]
    have hsign : 0 ≤ (ca - zsum (l.map i)) * (cb - zsum (l.map j)) :=
      Int.mul_nonneg (by omega) (by omega)
    have hneg : (ca - zsum (l.map i)) * (zsum (l.map j) - cb) =
        -((ca - zsum (l.map i)) * (cb - zsum (l.map j))) := by
      rw [← Int.mul_neg, Int.neg_sub]
    have hbr' : -(ca * cb) + zsum (l.map i) * cb + ca * zsum (l.map j) -
        zsum (l.map i) * zsum (l.map j) =
          (ca - zsum (l.map i)) * (zsum (l.map j) - cb) := by
      rw [hq, h1, h2]
      omega
    rw [hbr', hneg]
    omega
  rw [four_root_product_row l hnd i j ca cb]
  exact mul_nonpos_of_nonneg_of_nonpos
    (Int.mul_nonneg (M_nonneg l) (by omega)) hbr

/-- Four-root `name@ell` row: `(K - ell)(K - ell - 1) >= 0` for every integer
`K`, so this row is non-positive with no side condition.  Idempotency of the
indicator (`i x * i x = i x`) is used to identify the diagonal sum with `I`. -/
theorem four_root_power_row (l : List α) [BEq α] [LawfulBEq α] (hnd : l.Nodup)
    (i : α → Int) (ell : Int)
    (hidem : zsum (l.map (fun x => i x * i x)) = zsum (l.map i)) :
    dpair l (fun x y => -(ell * (ell + 1)) + (ell + ell) * (M l * i x) -
        (M l * (M l - 1)) * (i x * i y)) =
      -((M l * (M l - 1)) *
        ((zsum (l.map i) - ell) * ((zsum (l.map i) - ell) - 1))) := by
  have hsplit :
      (fun x y => -(ell * (ell + 1)) + (ell + ell) * (M l * i x) -
          (M l * (M l - 1)) * (i x * i y)) =
        (fun x y => (-(ell * (ell + 1))) + ((ell + ell) * (M l * i x)) +
          (-(M l * (M l - 1))) * (i x * i y)) := by
    funext x y
    rw [Int.neg_mul]
    omega
  rw [hsplit, dpair_add, dpair_add, dpair_const l hnd, dpair_xonly l hnd, dpair_smul,
    dpair_mul l hnd i i]
  simp only [zsum_map_add, zsum_map_mul_left, hidem]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm, Int.mul_one, Int.one_mul, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.sub_eq_add_neg]
  omega

/-- Four-root `name@ell` row is non-positive with no side condition. -/
theorem four_root_power_row_nonpos (l : List α) [BEq α] [LawfulBEq α]
    (hnd : l.Nodup) (i : α → Int) (ell : Int)
    (hidem : zsum (l.map (fun x => i x * i x)) = zsum (l.map i)) (hM : 1 ≤ M l) :
    dpair l (fun x y => -(ell * (ell + 1)) + (ell + ell) * (M l * i x) -
        (M l * (M l - 1)) * (i x * i y)) ≤ 0 := by
  rw [four_root_power_row l hnd i ell hidem]
  have hk : 0 ≤ M l * (M l - 1) := Int.mul_nonneg (M_nonneg l) (by omega)
  have hX : 0 ≤ (zsum (l.map i) - ell) * ((zsum (l.map i) - ell) - 1) :=
    mul_pred_nonneg _
  have hprod : 0 ≤ (M l * (M l - 1)) *
      ((zsum (l.map i) - ell) * ((zsum (l.map i) - ell) - 1)) :=
    Int.mul_nonneg hk hX
  omega

/-- Sanity check of the definitions on a three-element list: `M` counts, and the
paired sum of a separable coefficient matches the exchangeability formula. -/
example : M [1, 2, 3] = 3 := by decide

example : dpair [1, 2, 3] (fun x y => (x : Int) * y) =
    (zsum [(1 : Int), 2, 3]) * (zsum [(1 : Int), 2, 3]) -
      zsum [(1 : Int) * 1, 2 * 2, 3 * 3] := by
  have hnd : ([1, 2, 3] : List Nat).Nodup := by decide
  exact dpair_mul _ hnd (fun x => (x : Int)) (fun x => (x : Int))

end BookSampling
