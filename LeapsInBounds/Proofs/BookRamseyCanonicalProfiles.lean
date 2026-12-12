module

public import LeapsInBounds.Proofs.BookRamseyAttachmentCertificates

@[expose] public section

/-!
# Canonical path/cycle profiles of a rooted neighbourhood

The red graph induced on the red neighbourhood `S` of a vertex `v` has maximum
degree two (`BookRamseyDegreeTwelve.dH_le_two`), so each of its connected
components is an isolated vertex, a path or a cycle.  This module builds the
*canonical* representatives of those graphs and proves that the enumeration is
complete.

* `Comp` — a component: `path k` (`k ≥ 1`) or `cycle k` (`k ≥ 3`).
* `Comp.key` — the canonical sort key, `2k` for `path k` and `2k + 1` for
  `cycle k`, so that paths come before cycles of the same length.  This is the
  order that `verification/check_profiles.py` uses to build the keys of
  `certificates/degree12-profiles.json`.
* `profiles d` — the list of all canonical (nondecreasing in `key`) lists of
  components of total size `d`.  `mem_profiles_iff` proves that this is exactly
  the set of canonical lists of total size `d`, and `profiles_card_*` proves the
  four counts `70 / 106 / 156 / 232` that the certificates contain.
* `canonAdj d cs` — the adjacency matrix of the canonical profile `cs` on
  `Fin d`, obtained by laying the components out consecutively.
* `dcanon`, `ccan`, `termCapCanon`, `termSatCanon`, `chargeCanon`,
  `budgetCanon`, `allowedCanon` — the canonical counterparts of the terms of
  `BookRamseyAttachmentCertificates`.

`BookRamseyProfileTransport` then shows that a labeling of an actual
neighbourhood by a canonical profile transports every one of these quantities,
which turns `HasSeparatingWeights` from an assumption about the actual graph
into a statement about the canonical profiles.
-/

namespace LeapsInBounds.Proofs.BookRamseyCanonicalProfiles

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyAttachmentCertificates

/-! ### Components -/

/-- A connected component of a graph of maximum degree two: a path or a cycle. -/
inductive Comp : Type where
  | path (k : ℕ) : Comp
  | cycle (k : ℕ) : Comp
  deriving DecidableEq, Repr

/-- Number of vertices of a component. -/
def Comp.size : Comp → ℕ
  | .path k => k
  | .cycle k => k

/-- The canonical sort key: by size, paths before cycles of the same size. -/
def Comp.key : Comp → ℕ
  | .path k => 2 * k
  | .cycle k => 2 * k + 1

/-- A component is admissible when it is a nonempty path or a cycle of length at
least three. -/
def Comp.valid : Comp → Bool
  | .path k => decide (1 ≤ k)
  | .cycle k => decide (3 ≤ k)

/-- The propositional form of `Comp.valid`. -/
def Comp.Valid (c : Comp) : Prop := c.valid = true

theorem Comp.size_pos {c : Comp} (h : c.Valid) : 1 ≤ c.size := by
  cases c with
  | path k =>
    simp only [Comp.Valid, Comp.valid, decide_eq_true_eq] at h
    simp [Comp.size]; omega
  | cycle k =>
    simp only [Comp.Valid, Comp.valid, decide_eq_true_eq] at h
    simp [Comp.size]; omega

theorem Comp.key_pos {c : Comp} (h : c.Valid) : 2 ≤ c.key := by
  cases c with
  | path k =>
    simp only [Comp.Valid, Comp.valid, decide_eq_true_eq] at h
    simp [Comp.key]; omega
  | cycle k =>
    simp only [Comp.Valid, Comp.valid, decide_eq_true_eq] at h
    simp [Comp.key]; omega

/-! ### Total size of a list of components -/

/-- Total number of vertices of a list of components. -/
def totalSize : List Comp → ℕ
  | [] => 0
  | c :: cs => c.size + totalSize cs

@[simp] theorem totalSize_nil : totalSize [] = 0 := rfl

@[simp] theorem totalSize_cons (c : Comp) (cs : List Comp) :
    totalSize (c :: cs) = c.size + totalSize cs := rfl

/-! ### A kernel-reducible `flatMap` -/

/-- `flatMap` on lists, defined by a fold so that it reduces in the kernel. -/
def flatMapL {α β : Type} (l : List α) (f : α → List β) : List β :=
  l.foldr (fun x acc => f x ++ acc) []

theorem flatMapL_nil {α β : Type} (f : α → List β) : flatMapL [] f = [] := rfl

theorem flatMapL_cons {α β : Type} (a : α) (l : List α) (f : α → List β) :
    flatMapL (a :: l) f = f a ++ flatMapL l f := rfl

theorem mem_flatMapL {α β : Type} {l : List α} {f : α → List β} {x : β} :
    x ∈ flatMapL l f ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp [flatMapL]
  | cons a l ih =>
    rw [flatMapL_cons, List.mem_append, ih]
    constructor
    · rintro (h | ⟨b, hb, h⟩)
      · exact ⟨a, List.mem_cons_self .., h⟩
      · exact ⟨b, List.mem_cons_of_mem a hb, h⟩
    · rintro ⟨b, hb, h⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl h
      · exact Or.inr ⟨b, hb, h⟩

/-! ### The enumeration of canonical profiles -/

/-- The boolean test used to filter the components that may follow `lo`. -/
def compOK (lo : Comp) (n : ℕ) (c : Comp) : Bool :=
  c.valid && Nat.ble lo.key c.key && Nat.ble c.size n

theorem compOK_iff (lo : Comp) (n : ℕ) (c : Comp) :
    compOK lo n c = true ↔ c.Valid ∧ lo.key ≤ c.key ∧ c.size ≤ n := by
  unfold compOK Comp.Valid
  simp only [Bool.and_eq_true, Nat.ble_eq, and_assoc]

/-- The components that may follow a component `lo` in a canonical list of total
size at most `n`: every admissible component of size at most `n` whose key is at
least `lo.key`. -/
def compRange (lo : Comp) (n : ℕ) : List Comp :=
  (flatMapL (List.range n) fun i => [Comp.path (i + 1), Comp.cycle (i + 1)]).filter
    (compOK lo n)

theorem mem_compRange_size {n i : ℕ} (hi : i < n) {c : Comp}
    (h : c = Comp.path (i + 1) ∨ c = Comp.cycle (i + 1)) : c.size ≤ n := by
  rcases h with rfl | rfl <;> simp only [Comp.size] <;> omega

theorem mem_compRange {lo : Comp} {n : ℕ} {c : Comp} :
    c ∈ compRange lo n ↔ c.Valid ∧ lo.key ≤ c.key ∧ c.size ≤ n := by
  unfold compRange
  rw [List.mem_filter, compOK_iff, mem_flatMapL]
  simp only [List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨i, hi, h⟩, hv, hk, hn⟩
    exact ⟨hv, hk, mem_compRange_size hi h⟩
  · rintro ⟨hv, hk, hn⟩
    have hc1 := Comp.size_pos hv
    refine ⟨⟨c.size - 1, by omega, ?_⟩, hv, hk, hn⟩
    cases c with
    | path k =>
      simp only [Comp.size] at hc1 ⊢
      exact Or.inl (congrArg Comp.path (by omega))
    | cycle k =>
      simp only [Comp.size] at hc1 ⊢
      exact Or.inr (congrArg Comp.cycle (by omega))

/-- All canonical lists of components of total size `n` whose components are at
least `lo` in the canonical order.  The recursion is on the fuel, which only has
to be at least `n`. -/
def profileListsAux : ℕ → ℕ → Comp → List (List Comp)
  | 0, n, _ => if n = 0 then [[]] else []
  | fuel + 1, n, lo =>
      if n = 0 then [[]]
      else flatMapL (compRange lo n) fun c =>
        (profileListsAux fuel (n - c.size) c).map (c :: ·)

/-- The canonical profiles on `d` vertices. -/
def profiles (d : ℕ) : List (List Comp) := profileListsAux (d + 1) d (Comp.path 1)

/-- **Completeness of the enumeration.**  Every canonical list of components of
total size `n`, all of whose components are admissible and at least `lo`, is
produced by `profileListsAux`. -/
theorem mem_profileListsAux {fuel n : ℕ} (hfuel : n ≤ fuel) {lo : Comp}
    {cs : List Comp} (hcan : cs.Pairwise (fun a b => a.key ≤ b.key))
    (hval : ∀ b ∈ cs, b.Valid) (hmin : ∀ b ∈ cs, lo.key ≤ b.key)
    (hsize : totalSize cs = n) : cs ∈ profileListsAux fuel n lo := by
  induction fuel generalizing n lo cs with
  | zero =>
    have hn : n = 0 := by omega
    have hcs : cs = [] := by
      cases cs with
      | nil => rfl
      | cons c cs' =>
        simp only [totalSize_cons] at hsize
        have hc1 := Comp.size_pos (hval c (List.mem_cons_self ..))
        omega
    subst hcs
    simp [profileListsAux, hn]
  | succ fuel ih =>
    by_cases hn : n = 0
    · have hcs : cs = [] := by
        cases cs with
        | nil => rfl
        | cons c cs' =>
          simp only [totalSize_cons] at hsize
          have hc1 := Comp.size_pos (hval c (List.mem_cons_self ..))
          omega
      subst hcs
      simp [profileListsAux, hn]
    · cases cs with
      | nil => simp only [totalSize_nil] at hsize; omega
      | cons c cs' =>
        simp only [profileListsAux, if_neg hn]
        rw [mem_flatMapL]
        refine ⟨c, ?_, ?_⟩
        · rw [mem_compRange]
          refine ⟨hval c (List.mem_cons_self ..), hmin c (List.mem_cons_self ..), ?_⟩
          simp only [totalSize_cons] at hsize
          have hc1 := Comp.size_pos (hval c (List.mem_cons_self ..))
          omega
        · rw [List.mem_map]
          refine ⟨cs', ?_, rfl⟩
          obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hcan
          simp only [totalSize_cons] at hsize
          have hc1 := Comp.size_pos (hval c (List.mem_cons_self ..))
          refine ih (by omega) htail (fun b hb => hval b (List.mem_cons_of_mem c hb))
            hhead (by omega)

/-- **Soundness of the enumeration.** -/
theorem profileListsAux_spec {fuel n : ℕ} {lo : Comp} {cs : List Comp}
    (h : cs ∈ profileListsAux fuel n lo) :
    cs.Pairwise (fun a b => a.key ≤ b.key) ∧ (∀ b ∈ cs, b.Valid) ∧
      (∀ b ∈ cs, lo.key ≤ b.key) ∧ totalSize cs = n := by
  induction fuel generalizing n lo cs with
  | zero =>
    simp only [profileListsAux] at h
    by_cases hn : n = 0
    · simp [hn] at h
      subst h
      simp [hn]
    · simp [hn] at h
  | succ fuel ih =>
    simp only [profileListsAux] at h
    by_cases hn : n = 0
    · simp [hn] at h
      subst h
      simp [hn]
    · simp only [if_neg hn] at h
      rw [mem_flatMapL] at h
      rcases h with ⟨c, hc, hmap⟩
      rw [List.mem_map] at hmap
      rcases hmap with ⟨cs', hcs', rfl⟩
      obtain ⟨hcan, hval, hmin, hsize⟩ := ih hcs'
      rw [mem_compRange] at hc
      refine ⟨List.pairwise_cons.mpr ⟨hmin, hcan⟩, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hc.1
        · exact hval b hb
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hc.2.1
        · exact le_trans hc.2.1 (hmin b hb)
      · simp only [totalSize_cons, hsize]
        omega

/-- **The enumeration is exactly the set of canonical lists of total size `d`.** -/
theorem mem_profiles_iff {d : ℕ} {cs : List Comp} :
    cs ∈ profiles d ↔ cs.Pairwise (fun a b => a.key ≤ b.key) ∧
      (∀ b ∈ cs, b.Valid) ∧ totalSize cs = d := by
  unfold profiles
  constructor
  · intro h
    obtain ⟨hcan, hval, _, hsize⟩ := profileListsAux_spec h
    exact ⟨hcan, hval, hsize⟩
  · rintro ⟨hcan, hval, hsize⟩
    refine mem_profileListsAux (by omega) hcan hval ?_ hsize
    intro b hb
    have hb2 := Comp.key_pos (hval b hb)
    have h1 : (Comp.path 1).key = 2 := rfl
    rw [h1]
    omega

/- The four counts of the certificates. -/
set_option maxRecDepth 2000000 in
theorem profiles_card_nine : (profiles 9).length = 70 := by decide

set_option maxRecDepth 2000000 in
theorem profiles_card_ten : (profiles 10).length = 106 := by decide

set_option maxRecDepth 2000000 in
theorem profiles_card_eleven : (profiles 11).length = 156 := by decide

set_option maxRecDepth 2000000 in
theorem profiles_card_twelve : (profiles 12).length = 232 := by decide

/-! ### The adjacency matrix of a canonical profile -/

/-- Adjacency of a single component whose first vertex has index `off`. -/
def compAdj (c : Comp) (off i j : ℕ) : ℤ :=
  match c with
  | .path k =>
      if off ≤ i ∧ i < off + k ∧ off ≤ j ∧ j < off + k ∧ (i + 1 = j ∨ j + 1 = i) then 1 else 0
  | .cycle k =>
      if off ≤ i ∧ i < off + k ∧ off ≤ j ∧ j < off + k ∧
          (i + 1 = j ∨ j + 1 = i ∨ (i = off ∧ j = off + k - 1) ∨ (j = off ∧ i = off + k - 1))
        then 1 else 0

/-- Adjacency of the canonical layout of a list of components starting at `off`. -/
def canonAdjAux : List Comp → ℕ → ℕ → ℕ → ℤ
  | [], _, _, _ => 0
  | c :: cs, off, i, j => max (compAdj c off i j) (canonAdjAux cs (off + c.size) i j)

/-- The adjacency matrix of the canonical profile `cs` on `Fin d`. -/
def canonAdj (d : ℕ) (cs : List Comp) (i j : Fin d) : ℤ := canonAdjAux cs 0 i.val j.val

/-! ### The canonical counterparts of the terms of the attachment certificate -/

/-- Red degree of `i` inside the canonical profile. -/
def dcanon (d : ℕ) (cs : List Comp) (i : Fin d) : ℤ :=
  ∑ j : Fin d, canonAdj d cs i j

/-- Number of common red neighbours of `i` and `j` inside the canonical
profile. -/
def ccan (d : ℕ) (cs : List Comp) (i j : Fin d) : ℤ :=
  ∑ x : Fin d, canonAdj d cs i x * canonAdj d cs x j

/-- Capacity of the term at the ordered pair `(i, j)` of the canonical
profile. -/
def termCapCanon (d : ℕ) (cs : List Comp) (i j : Fin d) : ℤ :=
  if i = j then (d : ℤ) - 1 - dcanon d cs i
  else if canonAdj d cs i j = 1 then 1 - ccan d cs i j
  else 9 - ((d : ℤ) - 2 - dcanon d cs i - dcanon d cs j + ccan d cs i j)

/-- Whether the term at `(i, j)` is charged by the attachment `m`. -/
def termSatCanon (d : ℕ) (cs : List Comp) (m : Finset (Fin d)) (i j : Fin d) : ℤ :=
  if i = j then (if i ∈ m then 1 else 0)
  else if canonAdj d cs i j = 1 then (if i ∈ m ∧ j ∈ m then 1 else 0)
  else (if i ∉ m ∧ j ∉ m then 1 else 0)

/-- Charge of an attachment mask of the canonical profile under `wt`. -/
def chargeCanon (d : ℕ) (cs : List Comp) (wt : Fin d → Fin d → ℕ) (m : Finset (Fin d)) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d, (wt i j : ℤ) * termSatCanon d cs m i j

/-- Total capacity of the weighting `wt` of the canonical profile. -/
def budgetCanon (d : ℕ) (cs : List Comp) (wt : Fin d → Fin d → ℕ) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d, (wt i j : ℤ) * termCapCanon d cs i j

/-- The admissibility conditions that both checkers impose on an attachment mask
of the canonical profile.  This is `BookRamseyAttachmentCertificates.allowed`
with `S` replaced by `Fin d`; the first condition `m ⊆ S` is automatic. -/
def allowedCanon (d : ℕ) (cs : List Comp) (m : Finset (Fin d)) : Prop :=
  (m.card : ℤ) + max 0 (14 - (d : ℤ)) ≤ (d : ℤ) ∧
  (∀ i ∈ Finset.univ \ m,
      (((Finset.univ \ m).erase i).filter (fun j => canonAdj d cs i j = 0)).card ≤ 9) ∧
  (∀ i j : Fin d, i ≠ j → termCapCanon d cs i j ≤ 0 → termSatCanon d cs m i j ≤ 0)

/-- **The canonical per-profile certificate.**  A weighting of the terms of the
canonical profile `cs` on `d` vertices whose budget is strictly separated by the
charge of every admissible attachment mask, when `t` vertices are attached. -/
def CanonicalSeparating (d : ℕ) (cs : List Comp) (t : ℕ) : Prop :=
  ∃ wt : Fin d → Fin d → ℕ,
    ∀ m : Finset (Fin d), allowedCanon d cs m →
      budgetCanon d cs wt < (t : ℤ) * chargeCanon d cs wt m

end LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
