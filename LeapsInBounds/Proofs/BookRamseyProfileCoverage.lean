module

public import LeapsInBounds.Proofs.BookRamseyProfileTransport

@[expose] public section

/-!
# Coverage: every rooted red neighbourhood is labeled by a canonical profile

`BookRamseyProfileTransport` reduces the exclusion of a root of red degree `d` to
two hypotheses: the *classification* `ProfileCoverage d` and one certificate per
canonical profile of `profiles d`.  This module proves the classification.

The red graph induced on the red neighbourhood `S` of a vertex has maximum degree
two (`BookRamseyDegreeTwelve.dH_le_two`), so each of its connected components is a
path or a cycle, and the components can be laid out consecutively in
nondecreasing `Comp.key` order.  That is exactly the content of

* `path_or_cycle` — a nonempty connected vertex set all of whose vertices have at
  most two neighbours inside it is a `Comp`, with an explicit enumeration whose
  adjacency is `compAdj c 0`;
* `profile_of_graph` — a graph on a finite vertex set `V` whose degrees inside `V`
  are at most two is labeled by a canonical list of components of total size
  `V.card`;
* `profileCoverage` — `ProfileCoverage d` for every `d ≥ 1`.

The two graph-theoretic facts that carry the weight are

* `conn_erase_of_deg_le_one` — removing a vertex of degree at most one from a
  connected set leaves it connected, and
* `conn_erase_of_all_two` — removing any vertex from a connected set all of whose
  degrees are two leaves it connected.  The proof separates the remainder into
  the two reachability classes `A` and `B`, shows that the removed vertex has
  exactly one neighbour in each, and then contradicts `no_pendant`: a finite
  graph cannot have one vertex of degree one and all others of degree two.
-/

namespace LeapsInBounds.Proofs.BookRamseyProfileCoverage

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyAttachmentCertificates
open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyProfileTransport

/-! ### Graphs on `Fin n` -/

/-- A symmetric loopless graph with `0/1` adjacency. -/
structure IsGraph {n : ℕ} (g : Fin n → Fin n → ℤ) : Prop where
  symm : ∀ i j, g i j = g j i
  loopless : ∀ i, g i i = 0
  binary : ∀ i j, g i j = 0 ∨ g i j = 1

/-- The neighbours of `v` inside `V`. -/
def nbr {n : ℕ} (g : Fin n → Fin n → ℤ) (V : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  V.filter (fun w => g v w = 1)

theorem mem_nbr {n : ℕ} {g : Fin n → Fin n → ℤ} {V : Finset (Fin n)} {v w : Fin n} :
    w ∈ nbr g V v ↔ w ∈ V ∧ g v w = 1 := by
  simp [nbr]

theorem nbr_mono {n : ℕ} {g : Fin n → Fin n → ℤ} {V W : Finset (Fin n)} (h : W ⊆ V)
    (v : Fin n) : nbr g W v ⊆ nbr g V v := by
  intro w hw
  rw [mem_nbr] at hw ⊢
  exact ⟨h hw.1, hw.2⟩

theorem nbr_erase {n : ℕ} (g : Fin n → Fin n → ℤ) (V : Finset (Fin n)) (x v : Fin n) :
    nbr g (V.erase x) v = (nbr g V v).erase x := by
  ext w
  simp only [nbr, Finset.mem_filter, Finset.mem_erase]
  tauto

theorem nbr_eq_of_subset {n : ℕ} {g : Fin n → Fin n → ℤ} {A W : Finset (Fin n)}
    (hAW : A ⊆ W) (hcl : ∀ w ∈ A, nbr g W w ⊆ A) (w : Fin n) (hw : w ∈ A) :
    nbr g A w = nbr g W w := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro z hz
    rw [mem_nbr] at hz ⊢
    exact ⟨hAW hz.1, hz.2⟩
  · intro z hz
    exact (mem_nbr).mpr ⟨hcl w hw hz, (mem_nbr.mp hz).2⟩

/-- Adjacency inside `V`. -/
def adjIn {n : ℕ} (g : Fin n → Fin n → ℤ) (V : Finset (Fin n)) (a b : Fin n) : Prop :=
  a ∈ V ∧ b ∈ V ∧ g a b = 1

theorem adjIn_symm {n : ℕ} {g : Fin n → Fin n → ℤ} (hg : IsGraph g) {V : Finset (Fin n)}
    {a b : Fin n} (h : adjIn g V a b) : adjIn g V b a :=
  ⟨h.2.1, h.1, by rw [hg.symm]; exact h.2.2⟩

/-- `W` has no edge to `V \ W`. -/
def closedIn {n : ℕ} (g : Fin n → Fin n → ℤ) (V W : Finset (Fin n)) : Prop :=
  ∀ v ∈ W, ∀ w ∈ V, g v w = 1 → w ∈ W

/-- `W` is connected in `g`. -/
def connIn {n : ℕ} (g : Fin n → Fin n → ℤ) (W : Finset (Fin n)) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, Relation.ReflTransGen (adjIn g W) a b

open Classical in
/-- The canonical sort key of a connected component: `2 * |W|` for a path and
`2 * |W| + 1` for a cycle, i.e. when every vertex has two neighbours inside `W`. -/
def keyOf {n : ℕ} (g : Fin n → Fin n → ℤ) (W : Finset (Fin n)) : ℕ :=
  2 * W.card + if ∀ v ∈ W, (nbr g W v).card = 2 then 1 else 0

theorem keyOf_of_not_all_two {n : ℕ} {g : Fin n → Fin n → ℤ} {W : Finset (Fin n)}
    (h : ∃ v ∈ W, (nbr g W v).card ≠ 2) : keyOf g W = 2 * W.card := by
  obtain ⟨v, hv, hv2⟩ := h
  by_cases hall : ∀ v ∈ W, (nbr g W v).card = 2
  · exfalso; exact hv2 (hall v hv)
  · unfold keyOf
    rw [if_neg hall]
    omega

theorem keyOf_of_all_two {n : ℕ} {g : Fin n → Fin n → ℤ} {W : Finset (Fin n)}
    (h : ∀ v ∈ W, (nbr g W v).card = 2) : keyOf g W = 2 * W.card + 1 := by
  unfold keyOf
  rw [if_pos h]

/-- Equality of two `Fin` values given by explicit numerals. -/
theorem fin_mk_eq {k : ℕ} {a b : ℕ} (ha : a < k) (hb : b < k) (h : a = b) :
    (⟨a, ha⟩ : Fin k) = ⟨b, hb⟩ := Fin.ext h

/-! ### Walks -/

theorem reflTransGen_symm {α : Type} {r : α → α → Prop} (hr : ∀ x y, r x y → r y x)
    {a b : α} (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih => exact ih.head (hr b c hbc)

theorem exists_step_out {α : Type} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) {P : α → Prop} (ha : P a) (hb : ¬ P b) :
    ∃ w z, r w z ∧ P w ∧ ¬ P z := by
  induction h with
  | refl => exact absurd ha hb
  | @tail b c _ hbc ih =>
    by_cases hPb : P b
    · exact ⟨b, c, hbc, hPb, hb⟩
    · exact ih hPb

theorem exists_adj_of_reflTransGen {α : Type} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) (hne : a ≠ b) : ∃ z, r a z := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail b c _ hbc ih =>
    by_cases hab : a = b
    · exact ⟨c, hab ▸ hbc⟩
    · exact ih hab

/-! ### The canonical adjacency `compAdj` -/

theorem compAdj_eq_zero_or_one (c : Comp) (off i j : ℕ) :
    compAdj c off i j = 0 ∨ compAdj c off i j = 1 := by
  cases c <;> simp only [compAdj] <;> split_ifs <;> simp

theorem compAdj_eq_zero_of_lt (c : Comp) (off i j : ℕ) (h : i < off ∨ j < off) :
    compAdj c off i j = 0 := by
  cases c <;> simp only [compAdj] <;> split_ifs <;> first | rfl | omega

theorem compAdj_eq_zero_of_ge (c : Comp) (off i j : ℕ)
    (h : off + c.size ≤ i ∨ off + c.size ≤ j) : compAdj c off i j = 0 := by
  cases c <;> simp only [compAdj, Comp.size] at h ⊢ <;> split_ifs <;> first | rfl | omega

theorem compAdj_shift (c : Comp) (off i j : ℕ) (hi : off ≤ i) (hj : off ≤ j) :
    compAdj c off i j = compAdj c 0 (i - off) (j - off) := by
  cases c with
  | path k =>
    simp only [compAdj, Nat.zero_add]
    by_cases h : off ≤ i ∧ i < off + k ∧ off ≤ j ∧ j < off + k ∧ (i + 1 = j ∨ j + 1 = i)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  | cycle k =>
    simp only [compAdj, Nat.zero_add]
    by_cases h : off ≤ i ∧ i < off + k ∧ off ≤ j ∧ j < off + k ∧
        (i + 1 = j ∨ j + 1 = i ∨ (i = off ∧ j = off + k - 1) ∨ (j = off ∧ i = off + k - 1))
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem compAdj_path_succ {k i j : ℕ} (hi : i < k) (hj : j < k)
    (h : i + 1 = j ∨ j + 1 = i) : compAdj (.path k) 0 i j = 1 := by
  simp only [compAdj, Nat.zero_add]
  exact if_pos ⟨by omega, by omega, by omega, by omega, h⟩

theorem compAdj_cycle_adj {k i j : ℕ} (hi : i < k) (hj : j < k)
    (h : i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j = k - 1) ∨ (j = 0 ∧ i = k - 1)) :
    compAdj (.cycle k) 0 i j = 1 := by
  simp only [compAdj, Nat.zero_add]
  exact if_pos ⟨by omega, by omega, by omega, by omega, h⟩

theorem compAdj_path_shift {k i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hi' : i ≤ k) (hj' : j ≤ k) :
    compAdj (.path k) 0 (i - 1) (j - 1) = compAdj (.path (k + 1)) 0 i j := by
  simp only [compAdj, Nat.zero_add]
  by_cases h : 0 ≤ i - 1 ∧ i - 1 < k ∧ 0 ≤ j - 1 ∧ j - 1 < k ∧
      (i - 1 + 1 = j - 1 ∨ j - 1 + 1 = i - 1)
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem compAdj_path_embed {k i j : ℕ} (hi : i < k) (hj : j < k) :
    compAdj (.path k) 0 i j = compAdj (.path (k + 1)) 0 i j := by
  simp only [compAdj, Nat.zero_add]
  by_cases h : 0 ≤ i ∧ i < k ∧ 0 ≤ j ∧ j < k ∧ (i + 1 = j ∨ j + 1 = i)
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem compAdj_path_to_cycle {k i j : ℕ} (hi : i < k) (hj : j < k) :
    compAdj (.path k) 0 i j = compAdj (.cycle (k + 1)) 0 i j := by
  simp only [compAdj, Nat.zero_add]
  by_cases h : 0 ≤ i ∧ i < k ∧ 0 ≤ j ∧ j < k ∧ (i + 1 = j ∨ j + 1 = i)
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem compAdj_path_rev {k i j : ℕ} (hi : i < k) (hj : j < k) :
    compAdj (.path k) 0 (k - 1 - i) (k - 1 - j) = compAdj (.path k) 0 i j := by
  simp only [compAdj, Nat.zero_add]
  by_cases h : 0 ≤ k - 1 - i ∧ k - 1 - i < k ∧ 0 ≤ k - 1 - j ∧ k - 1 - j < k ∧
      (k - 1 - i + 1 = k - 1 - j ∨ k - 1 - j + 1 = k - 1 - i)
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem canonAdjAux_eq_zero_or_one : ∀ (cs : List Comp) (off i j : ℕ),
    canonAdjAux cs off i j = 0 ∨ canonAdjAux cs off i j = 1
  | [], _, _, _ => Or.inl rfl
  | c :: cs, off, i, j => by
    simp only [canonAdjAux]
    rcases compAdj_eq_zero_or_one c off i j with h | h <;>
      rcases canonAdjAux_eq_zero_or_one cs (off + c.size) i j with h' | h' <;>
      (rw [h, h']; omega)

theorem canonAdjAux_eq_zero_of_lt : ∀ (cs : List Comp) (off i j : ℕ),
    (i < off ∨ j < off) → canonAdjAux cs off i j = 0
  | [], _, _, _, _ => rfl
  | c :: cs, off, i, j, h => by
    simp only [canonAdjAux]
    rw [compAdj_eq_zero_of_lt c off i j h,
        canonAdjAux_eq_zero_of_lt cs (off + c.size) i j (by omega)]
    omega

/-- `compAdj` is invariant under translating both the offset and the indices. -/
theorem compAdj_shift_gen (c : Comp) (m off i j : ℕ) (hi : off ≤ i) (hj : off ≤ j) :
    compAdj c (m + off) i j = compAdj c m (i - off) (j - off) := by
  by_cases h : m + off ≤ i ∧ m + off ≤ j
  · have e1 := compAdj_shift c (m + off) i j h.1 h.2
    have e2 := compAdj_shift c m (i - off) (j - off) (by omega) (by omega)
    rw [e1, e2]
    have h1 : i - (m + off) = i - off - m := by omega
    have h2 : j - (m + off) = j - off - m := by omega
    rw [h1, h2]
  · have hlt : i < m + off ∨ j < m + off := by
      rcases not_and_or.mp h with hx | hx
      · exact Or.inl (Nat.lt_of_not_le hx)
      · exact Or.inr (Nat.lt_of_not_le hx)
    rw [compAdj_eq_zero_of_lt c (m + off) i j hlt,
        compAdj_eq_zero_of_lt c m (i - off) (j - off) (by
          rcases hlt with hx | hx
          · left; omega
          · right; omega)]

theorem canonAdjAux_shift_gen : ∀ (cs : List Comp) (m off i j : ℕ), off ≤ i → off ≤ j →
    canonAdjAux cs (m + off) i j = canonAdjAux cs m (i - off) (j - off)
  | [], _, _, _, _, _, _ => rfl
  | c :: cs, m, off, i, j, hi, hj => by
    simp only [canonAdjAux]
    rw [compAdj_shift_gen c m off i j hi hj]
    rw [show m + off + c.size = (m + c.size) + off by omega,
        canonAdjAux_shift_gen cs (m + c.size) off i j hi hj]

theorem canonAdjAux_shift (cs : List Comp) (off i j : ℕ) (hi : off ≤ i) (hj : off ≤ j) :
    canonAdjAux cs off i j = canonAdjAux cs 0 (i - off) (j - off) := by
  have := canonAdjAux_shift_gen cs 0 off i j hi hj
  simpa using this

theorem max_eq_left_of_zero {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0) : max a b = a := by
  omega

theorem max_eq_right_of_zero {a b : ℤ} (ha : a = 0) (hb : b = 0 ∨ b = 1) : max a b = b := by
  omega

/-! ### Enumerations -/

theorem exists_preimage {n : ℕ} {W : Finset (Fin n)} {k : ℕ} {e : Fin k → Fin n}
    (heW : ∀ a, e a ∈ W) (hinj : Function.Injective e) (hk : k = W.card)
    {y : Fin n} (hy : y ∈ W) : ∃ a, e a = y := by
  have himg : Finset.image e Finset.univ = W := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
      exact heW a
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hk]
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (himg ▸ hy)
  exact ⟨a, ha⟩

/-- The enumeration obtained by appending `x` to an enumeration of `k` vertices. -/
def appendF {n : ℕ} (x : Fin n) {k : ℕ} (e : Fin k → Fin n) (i : Fin (k + 1)) : Fin n :=
  if h : i.val = k then x else e ⟨i.val, by omega⟩

theorem appendF_eq {n : ℕ} (x : Fin n) {k : ℕ} (e : Fin k → Fin n) {i : Fin (k + 1)}
    (h : i.val = k) : appendF x e i = x := by
  simp only [appendF, dif_pos h]

theorem appendF_ne {n : ℕ} (x : Fin n) {k : ℕ} (e : Fin k → Fin n) {i : Fin (k + 1)}
    (h : i.val ≠ k) : appendF x e i = e ⟨i.val, by omega⟩ := by
  simp only [appendF, dif_neg h]

/-- A path enumeration can be reversed. -/
theorem reverse_enum {n : ℕ} {g : Fin n → Fin n → ℤ} {W : Finset (Fin n)} {k : ℕ}
    {e : Fin k → Fin n} (heW : ∀ a, e a ∈ W) (hinj : Function.Injective e)
    (hadj : ∀ a b, g (e a) (e b) = compAdj (.path k) 0 a.val b.val) (hk : 1 ≤ k) :
    ∃ e' : Fin k → Fin n, (∀ a, e' a ∈ W) ∧ Function.Injective e' ∧
      (∀ a b, g (e' a) (e' b) = compAdj (.path k) 0 a.val b.val) ∧
      (∀ j : Fin k, j.val = k - 1 → e' j = e ⟨0, by omega⟩) := by
  refine ⟨fun i => e ⟨k - 1 - i.val, by omega⟩, ?_, ?_, ?_, ?_⟩
  · intro a; exact heW _
  · intro a b h
    have h' : k - 1 - a.val = k - 1 - b.val := by
      have h2 := hinj h
      simpa using congrArg Fin.val h2
    exact Fin.ext (by omega)
  · intro a b
    dsimp only
    rw [hadj]
    exact compAdj_path_rev (by omega) (by omega)
  · intro j hj
    dsimp only
    exact congrArg e (fin_mk_eq _ _ (by omega))

/-- **Appending a pendant vertex.**  If `x` is adjacent to the last vertex of a path
enumeration and to no other one, the extended enumeration is a path of one more
vertex. -/
theorem append_path {n : ℕ} {g : Fin n → Fin n → ℤ} (hg : IsGraph g)
    {V W : Finset (Fin n)} {x : Fin n} {k : ℕ} {e : Fin k → Fin n}
    (hW : W ⊆ V) (heW : ∀ a, e a ∈ W) (hinj : Function.Injective e)
    (hadj : ∀ a b, g (e a) (e b) = compAdj (.path k) 0 a.val b.val)
    (hk : 1 ≤ k) (hxV : x ∈ V) (hxW : x ∉ W)
    (hlast : g x (e ⟨k - 1, by omega⟩) = 1)
    (huniq : ∀ a : Fin k, a.val ≠ k - 1 → g x (e a) = 0) :
    ∃ e' : Fin (k + 1) → Fin n, (∀ a, e' a ∈ V) ∧ Function.Injective e' ∧
      ∀ a b, g (e' a) (e' b) = compAdj (.path (k + 1)) 0 a.val b.val := by
  refine ⟨appendF x e, ?_, ?_, ?_⟩
  · intro a
    by_cases h : a.val = k
    · rw [appendF_eq x e h]; exact hxV
    · rw [appendF_ne x e h]; exact hW (heW _)
  · intro a b hab
    by_cases ha : a.val = k <;> by_cases hb : b.val = k
    · rw [appendF_eq x e ha, appendF_eq x e hb] at hab
      exact Fin.ext (by omega)
    · rw [appendF_eq x e ha, appendF_ne x e hb] at hab
      exfalso; exact hxW (hab ▸ heW _)
    · rw [appendF_ne x e ha, appendF_eq x e hb] at hab
      exfalso; exact hxW (hab.symm ▸ heW _)
    · rw [appendF_ne x e ha, appendF_ne x e hb] at hab
      have h' : a.val - 0 = b.val - 0 ∨ True := Or.inr trivial
      have h2 := hinj hab
      simp only [Fin.ext_iff] at h2
      exact Fin.ext (by omega)
  · intro a b
    by_cases ha : a.val = k <;> by_cases hb : b.val = k
    · rw [ha, hb, appendF_eq x e ha, appendF_eq x e hb, hg.loopless]
      have h0 : compAdj (.path (k + 1)) 0 k k = 0 := by
        simp only [compAdj, Nat.zero_add]
        split_ifs <;> first | rfl | omega
      exact h0.symm
    · rw [ha, appendF_eq x e ha, appendF_ne x e hb]
      by_cases hbk : b.val = k - 1
      · have h1 : g x (e ⟨b.val, by omega⟩) = 1 := by
          have hb' : (⟨b.val, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
            fin_mk_eq _ _ (by omega)
          rw [hb']; exact hlast
        rw [h1]
        exact (compAdj_path_succ (by omega) (by omega) (Or.inr (by omega))).symm
      · rw [huniq ⟨b.val, by omega⟩ hbk]
        have h0 : compAdj (.path (k + 1)) 0 k b.val = 0 := by
          simp only [compAdj, Nat.zero_add]
          split_ifs <;> first | rfl | omega
        exact h0.symm
    · rw [hb, appendF_ne x e ha, appendF_eq x e hb]
      by_cases hak : a.val = k - 1
      · have h1 : g (e ⟨a.val, by omega⟩) x = 1 := by
          have ha' : (⟨a.val, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
            fin_mk_eq _ _ (by omega)
          rw [ha', hg.symm]; exact hlast
        rw [h1]
        exact (compAdj_path_succ (by omega) (by omega) (Or.inl (by omega))).symm
      · have h0 : g (e ⟨a.val, by omega⟩) x = 0 := by
          rw [hg.symm]; exact huniq ⟨a.val, by omega⟩ hak
        rw [h0]
        have h0' : compAdj (.path (k + 1)) 0 a.val k = 0 := by
          simp only [compAdj, Nat.zero_add]
          split_ifs <;> first | rfl | omega
        exact h0'.symm
    · rw [appendF_ne x e ha, appendF_ne x e hb, hadj]
      exact compAdj_path_embed (by omega) (by omega)

/-- **Closing a path into a cycle.**  If `x` is adjacent to both ends of a path
enumeration and to no other vertex, the extended enumeration is a cycle. -/
theorem append_cycle {n : ℕ} {g : Fin n → Fin n → ℤ} (hg : IsGraph g)
    {V W : Finset (Fin n)} {x : Fin n} {k : ℕ} {e : Fin k → Fin n}
    (hW : W ⊆ V) (heW : ∀ a, e a ∈ W) (hinj : Function.Injective e)
    (hadj : ∀ a b, g (e a) (e b) = compAdj (.path k) 0 a.val b.val)
    (hk : 2 ≤ k) (hxV : x ∈ V) (hxW : x ∉ W)
    (hfirst : g x (e ⟨0, by omega⟩) = 1)
    (hlast : g x (e ⟨k - 1, by omega⟩) = 1)
    (huniq : ∀ a : Fin k, a.val ≠ 0 → a.val ≠ k - 1 → g x (e a) = 0) :
    ∃ e' : Fin (k + 1) → Fin n, (∀ a, e' a ∈ V) ∧ Function.Injective e' ∧
      ∀ a b, g (e' a) (e' b) = compAdj (.cycle (k + 1)) 0 a.val b.val := by
  refine ⟨appendF x e, ?_, ?_, ?_⟩
  · intro a
    by_cases h : a.val = k
    · rw [appendF_eq x e h]; exact hxV
    · rw [appendF_ne x e h]; exact hW (heW _)
  · intro a b hab
    by_cases ha : a.val = k <;> by_cases hb : b.val = k
    · rw [appendF_eq x e ha, appendF_eq x e hb] at hab
      exact Fin.ext (by omega)
    · rw [appendF_eq x e ha, appendF_ne x e hb] at hab
      exfalso; exact hxW (hab ▸ heW _)
    · rw [appendF_ne x e ha, appendF_eq x e hb] at hab
      exfalso; exact hxW (hab.symm ▸ heW _)
    · rw [appendF_ne x e ha, appendF_ne x e hb] at hab
      have h2 := hinj hab
      simp only [Fin.ext_iff] at h2
      exact Fin.ext (by omega)
  · intro a b
    by_cases ha : a.val = k <;> by_cases hb : b.val = k
    · rw [ha, hb, appendF_eq x e ha, appendF_eq x e hb, hg.loopless]
      have h0 : compAdj (.cycle (k + 1)) 0 k k = 0 := by
        simp only [compAdj, Nat.zero_add]
        split_ifs <;> first | rfl | omega
      exact h0.symm
    · rw [ha, appendF_eq x e ha, appendF_ne x e hb]
      by_cases hb0 : b.val = 0
      · have h1 : g x (e ⟨b.val, by omega⟩) = 1 := by
          have hb' : (⟨b.val, by omega⟩ : Fin k) = ⟨0, by omega⟩ := fin_mk_eq _ _ (by omega)
          rw [hb']; exact hfirst
        rw [h1]
        exact (compAdj_cycle_adj (by omega) (by omega)
          (Or.inr (Or.inr (Or.inr ⟨hb0, by omega⟩)))).symm
      · by_cases hbk : b.val = k - 1
        · have h1 : g x (e ⟨b.val, by omega⟩) = 1 := by
            have hb' : (⟨b.val, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
              fin_mk_eq _ _ (by omega)
            rw [hb']; exact hlast
          rw [h1]
          exact (compAdj_cycle_adj (by omega) (by omega) (Or.inr (Or.inl (by omega)))).symm
        · rw [huniq ⟨b.val, by omega⟩ hb0 hbk]
          have h0 : compAdj (.cycle (k + 1)) 0 k b.val = 0 := by
            simp only [compAdj, Nat.zero_add]
            split_ifs <;> first | rfl | omega
          exact h0.symm
    · rw [hb, appendF_ne x e ha, appendF_eq x e hb]
      by_cases ha0 : a.val = 0
      · have h1 : g (e ⟨a.val, by omega⟩) x = 1 := by
          have ha' : (⟨a.val, by omega⟩ : Fin k) = ⟨0, by omega⟩ := fin_mk_eq _ _ (by omega)
          rw [ha', hg.symm]; exact hfirst
        rw [h1]
        exact (compAdj_cycle_adj (by omega) (by omega)
          (Or.inr (Or.inr (Or.inl ⟨ha0, by omega⟩)))).symm
      · by_cases hak : a.val = k - 1
        · have h1 : g (e ⟨a.val, by omega⟩) x = 1 := by
            have ha' : (⟨a.val, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
              fin_mk_eq _ _ (by omega)
            rw [ha', hg.symm]; exact hlast
          rw [h1]
          exact (compAdj_cycle_adj (by omega) (by omega) (Or.inl (by omega))).symm
        · have h0 : g (e ⟨a.val, by omega⟩) x = 0 := by
            rw [hg.symm]; exact huniq ⟨a.val, by omega⟩ ha0 hak
          rw [h0]
          have h0' : compAdj (.cycle (k + 1)) 0 a.val k = 0 := by
            simp only [compAdj, Nat.zero_add]
            split_ifs <;> first | rfl | omega
          exact h0'.symm
    · rw [appendF_ne x e ha, appendF_ne x e hb, hadj]
      exact compAdj_path_to_cycle (by omega) (by omega)

/-! ### Degrees of the canonical layouts -/

theorem card_nbr_of_path_interior {n : ℕ} {g : Fin n → Fin n → ℤ} {W : Finset (Fin n)}
    {k : ℕ} {e : Fin k → Fin n} {c : Comp}
    (heW : ∀ a, e a ∈ W) (hinj : Function.Injective e)
    (hadj : ∀ a b, g (e a) (e b) = compAdj c 0 a.val b.val)
    (hc : c = .path k) (a : Fin k) (h0 : 0 < a.val) (h1 : a.val + 1 < k) :
    2 ≤ (nbr g W (e a)).card := by
  rw [hc] at hadj
  have hp : e ⟨a.val - 1, by omega⟩ ∈ nbr g W (e a) := by
    refine (mem_nbr).mpr ⟨heW _, ?_⟩
    rw [hadj]
    exact compAdj_path_succ (by omega) (by omega) (Or.inr (Nat.sub_add_cancel h0))
  have hq : e ⟨a.val + 1, h1⟩ ∈ nbr g W (e a) := by
    refine (mem_nbr).mpr ⟨heW _, ?_⟩
    rw [hadj]
    exact compAdj_path_succ (by omega) h1 (Or.inl rfl)
  have hne : e ⟨a.val - 1, by omega⟩ ≠ e ⟨a.val + 1, h1⟩ := by
    intro h
    have h' : a.val - 1 = a.val + 1 := by
      have h2 := hinj h
      simpa using congrArg Fin.val h2
    omega
  have hsub : ({e ⟨a.val - 1, by omega⟩, e ⟨a.val + 1, h1⟩} : Finset (Fin n)) ⊆
      nbr g W (e a) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hc' := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc'
  exact hc'

theorem card_nbr_of_cycle {n : ℕ} {g : Fin n → Fin n → ℤ} {W : Finset (Fin n)}
    {k : ℕ} {e : Fin k → Fin n} {c : Comp}
    (heW : ∀ a, e a ∈ W) (hinj : Function.Injective e)
    (hadj : ∀ a b, g (e a) (e b) = compAdj c 0 a.val b.val)
    (hc : c = .cycle k) (hk : 3 ≤ k) (a : Fin k) : 2 ≤ (nbr g W (e a)).card := by
  rw [hc] at hadj
  let p : ℕ := if a.val = 0 then k - 1 else a.val - 1
  let q : ℕ := if a.val = k - 1 then 0 else a.val + 1
  have hp_lt : p < k := by dsimp [p]; split_ifs <;> omega
  have hq_lt : q < k := by dsimp [q]; split_ifs <;> omega
  have hp_adj : compAdj (.cycle k) 0 a.val p = 1 :=
    compAdj_cycle_adj (by omega) hp_lt (by dsimp [p]; split_ifs <;> omega)
  have hq_adj : compAdj (.cycle k) 0 a.val q = 1 :=
    compAdj_cycle_adj (by omega) hq_lt (by dsimp [q]; split_ifs <;> omega)
  have hpq : p ≠ q := by dsimp [p, q]; split_ifs <;> omega
  have hp : e ⟨p, hp_lt⟩ ∈ nbr g W (e a) := by
    refine (mem_nbr).mpr ⟨heW _, ?_⟩
    rw [hadj]; exact hp_adj
  have hq : e ⟨q, hq_lt⟩ ∈ nbr g W (e a) := by
    refine (mem_nbr).mpr ⟨heW _, ?_⟩
    rw [hadj]; exact hq_adj
  have hne : e ⟨p, hp_lt⟩ ≠ e ⟨q, hq_lt⟩ := by
    intro h
    have h' : p = q := by
      have h2 := hinj h
      simpa using congrArg Fin.val h2
    exact hpq h'
  have hsub : ({e ⟨p, hp_lt⟩, e ⟨q, hq_lt⟩} : Finset (Fin n)) ⊆ nbr g W (e a) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hc' := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc'
  exact hc'

/-! ### The two connectivity facts -/

/-- A finite graph cannot have one vertex of degree one and all the others of
degree two. -/
theorem no_pendant {n : ℕ} {g : Fin n → Fin n → ℤ} (hg : IsGraph g) :
    ∀ (m : ℕ) (A : Finset (Fin n)) (a : Fin n), A.card = m → a ∈ A →
      (nbr g A a).card = 1 → (∀ w ∈ A, w ≠ a → (nbr g A w).card = 2) → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A a hcard ha h1 h2
    have hmpos : 0 < m := by
      have := Finset.card_pos.mpr ⟨a, ha⟩; omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
    have hz_mem : z ∈ nbr g A a := by rw [hz]; exact Finset.mem_singleton_self z
    have hzA : z ∈ A := (mem_nbr.mp hz_mem).1
    have haz : g a z = 1 := (mem_nbr.mp hz_mem).2
    have hza : z ≠ a := fun h => by rw [h] at haz; rw [hg.loopless] at haz; omega
    set A' := A.erase a
    have hA'card : A'.card = m - 1 := by rw [Finset.card_erase_of_mem ha, hcard]
    have hzA' : z ∈ A' := Finset.mem_erase.mpr ⟨hza, hzA⟩
    have hgza : g z a = 1 := by rw [hg.symm]; exact haz
    have haN : a ∈ nbr g A z := (mem_nbr).mpr ⟨ha, hgza⟩
    have h1' : (nbr g A' z).card = 1 := by
      rw [nbr_erase, Finset.card_erase_of_mem haN]
      have := h2 z hzA hza
      omega
    have h2' : ∀ w ∈ A', w ≠ z → (nbr g A' w).card = 2 := by
      intro w hw hwz
      have hwA : w ∈ A := Finset.mem_of_mem_erase hw
      have hwa : w ≠ a := Finset.ne_of_mem_erase hw
      rw [nbr_erase]
      have hnot : a ∉ nbr g A w := by
        intro hm
        have hgw : g w a = 1 := (mem_nbr.mp hm).2
        have hgw' : g a w = 1 := by rw [hg.symm]; exact hgw
        have hwN : w ∈ nbr g A a := (mem_nbr).mpr ⟨hwA, hgw'⟩
        rw [hz, Finset.mem_singleton] at hwN
        exact hwz hwN
      rw [Finset.erase_eq_of_notMem hnot]
      exact h2 w hwA hwa
    exact ih (m - 1) (by omega) A' z hA'card hzA' h1' h2'

theorem card_ge_three_of_all_two {n : ℕ} {g : Fin n → Fin n → ℤ} (hg : IsGraph g)
    {V : Finset (Fin n)} (hV : V.Nonempty)
    (hdeg : ∀ v ∈ V, (nbr g V v).card = 2) : 3 ≤ V.card := by
  obtain ⟨x, hx⟩ := hV
  have hsub : nbr g V x ⊆ V.erase x := by
    intro w hw
    rw [mem_nbr] at hw
    refine Finset.mem_erase.mpr ⟨fun h => ?_, hw.1⟩
    rw [h] at hw
    rw [hg.loopless] at hw
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at h1
  have h2 := hdeg x hx
  omega

/-- Removing a vertex of degree at most one from a connected set leaves it
connected. -/
theorem conn_erase_of_deg_le_one {n : ℕ} {g : Fin n → Fin n → ℤ} (hg : IsGraph g)
    {V : Finset (Fin n)} {x : Fin n} (hx : x ∈ V) (hconn : connIn g V)
    (hdeg : (nbr g V x).card ≤ 1) : connIn g (V.erase x) := by
  intro a ha b hb
  have haV : a ∈ V := Finset.mem_of_mem_erase ha
  have hbV : b ∈ V := Finset.mem_of_mem_erase hb
  have key : ∀ {c}, Relation.ReflTransGen (adjIn g V) a c → c ∈ V.erase x →
      Relation.ReflTransGen (adjIn g (V.erase x)) a c := by
    intro c hc
    induction hc with
    | refl => intro _; exact .refl
    | @tail c d hab hcd ih =>
      intro hd
      by_cases hcx : c = x
      · rw [hcx] at hab hcd
        have sub : ∀ {a'}, Relation.ReflTransGen (adjIn g V) a' x → a' ∈ V.erase x →
            Relation.ReflTransGen (adjIn g (V.erase x)) a' d := by
          intro a' ha' hx'
          refine (Relation.ReflTransGen.head_induction_on ha'
            (motive := fun a' _ => a' ∈ V.erase x →
              Relation.ReflTransGen (adjIn g (V.erase x)) a' d) ?_ ?_) hx'
          · intro h
            exact absurd h (Finset.notMem_erase x V)
          · intro a' e hae hex ih' ha'
            by_cases hex' : e = x
            · rw [hex'] at hae
              have hae' : g a' x = 1 := hae.2.2
              have hxd : g x d = 1 := hcd.2.2
              have haN : a' ∈ nbr g V x := (mem_nbr).mpr ⟨hae.1, by rw [hg.symm]; exact hae'⟩
              have hdN : d ∈ nbr g V x := (mem_nbr).mpr ⟨hcd.2.1, hxd⟩
              have hsub2 : ({a', d} : Finset (Fin n)) ⊆ nbr g V x := by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> assumption
              by_cases hne' : a' = d
              · subst hne'; exact .refl
              · exfalso
                have hc2 := Finset.card_le_card hsub2
                rw [Finset.card_pair hne'] at hc2
                omega
            · have he : e ∈ V.erase x := Finset.mem_erase.mpr ⟨hex', hae.2.1⟩
              exact (ih' he).head ⟨ha', he, hae.2.2⟩
        exact sub hab ha
      · have hc' : c ∈ V.erase x := Finset.mem_erase.mpr ⟨hcx, hcd.1⟩
        exact (ih hc').tail ⟨hc', hd, hcd.2.2⟩
  exact key (hconn a haV b hbV) hb

/-- Removing any vertex from a connected set all of whose degrees are two leaves
it connected. -/
theorem conn_erase_of_all_two {n : ℕ} {g : Fin n → Fin n → ℤ} (hg : IsGraph g)
    {V : Finset (Fin n)} {x : Fin n} (hx : x ∈ V) (hconn : connIn g V)
    (hdeg : ∀ v ∈ V, (nbr g V v).card = 2) : connIn g (V.erase x) := by
  classical
  set W := V.erase x
  by_contra hnc
  unfold connIn at hnc
  push_neg at hnc
  obtain ⟨a, haW, b, hbW, hnab⟩ := hnc
  let A : Finset (Fin n) := W.filter (fun w => Relation.ReflTransGen (adjIn g W) a w)
  let B : Finset (Fin n) := W.filter (fun w => ¬ Relation.ReflTransGen (adjIn g W) a w)
  have haA : a ∈ A := by
    simp only [A, Finset.mem_filter]
    exact ⟨haW, .refl⟩
  have hbB : b ∈ B := by
    simp only [B, Finset.mem_filter]
    exact ⟨hbW, hnab⟩
  have hAsub : A ⊆ W := Finset.filter_subset _ W
  have hBsub : B ⊆ W := Finset.filter_subset _ W
  have hAcl : ∀ w ∈ A, nbr g W w ⊆ A := by
    intro w hw z hz
    simp only [A, Finset.mem_filter] at hw ⊢
    obtain ⟨hwW, hwR⟩ := hw
    obtain ⟨hzW, hzw⟩ := mem_nbr.mp hz
    exact ⟨hzW, hwR.tail ⟨hwW, hzW, hzw⟩⟩
  have hBcl : ∀ w ∈ B, nbr g W w ⊆ B := by
    intro w hw z hz
    simp only [B, Finset.mem_filter] at hw ⊢
    obtain ⟨hwW, hwR⟩ := hw
    obtain ⟨hzW, hzw⟩ := mem_nbr.mp hz
    refine ⟨hzW, fun hzR => hwR ?_⟩
    exact hzR.tail ⟨hzW, hwW, by rw [hg.symm]; exact hzw⟩
  have hxA : ∃ w ∈ A, g x w = 1 := by
    have hwalk : Relation.ReflTransGen (adjIn g V) a b :=
      hconn a (Finset.mem_of_mem_erase haW) b (Finset.mem_of_mem_erase hbW)
    obtain ⟨w, z, hwz, hwA, hzA⟩ :=
      exists_step_out hwalk haA (fun h => hnab (Finset.mem_filter.mp h).2)
    have hzx : z = x := by
      by_contra h2
      have hzW : z ∈ W := Finset.mem_erase.mpr ⟨h2, hwz.2.1⟩
      exact hzA (hAcl w hwA ((mem_nbr).mpr ⟨hzW, hwz.2.2⟩))
    exact ⟨w, hwA, by rw [← hzx, hg.symm]; exact hwz.2.2⟩
  have hxB : ∃ w ∈ B, g x w = 1 := by
    have hwalk : Relation.ReflTransGen (adjIn g V) b a :=
      hconn b (Finset.mem_of_mem_erase hbW) a (Finset.mem_of_mem_erase haW)
    obtain ⟨w, z, hwz, hwB, hzB⟩ :=
      exists_step_out hwalk hbB (fun h => (Finset.mem_filter.mp h).2 .refl)
    have hzx : z = x := by
      by_contra h2
      have hzW : z ∈ W := Finset.mem_erase.mpr ⟨h2, hwz.2.1⟩
      exact hzB (hBcl w hwB ((mem_nbr).mpr ⟨hzW, hwz.2.2⟩))
    exact ⟨w, hwB, by rw [← hzx, hg.symm]; exact hwz.2.2⟩
  obtain ⟨a₀, ha₀A, hxa₀⟩ := hxA
  obtain ⟨b₀, hb₀B, hxb₀⟩ := hxB
  have ha₀N : a₀ ∈ nbr g V x := (mem_nbr).mpr ⟨Finset.mem_of_mem_erase (hAsub ha₀A), hxa₀⟩
  have hb₀N : b₀ ∈ nbr g V x := (mem_nbr).mpr ⟨Finset.mem_of_mem_erase (hBsub hb₀B), hxb₀⟩
  have ha₀b₀ : a₀ ≠ b₀ := fun h => by
    have h1 : b₀ ∈ A := by rw [← h]; exact ha₀A
    exact (Finset.mem_filter.mp hb₀B).2 (Finset.mem_filter.mp h1).2
  have hNx : nbr g V x = {a₀, b₀} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    · rw [hdeg x hx, Finset.card_pair ha₀b₀]
  have hAdeg : (nbr g A a₀).card = 1 := by
    rw [nbr_eq_of_subset hAsub hAcl a₀ ha₀A]
    rw [nbr_erase, Finset.card_erase_of_mem
      ((mem_nbr).mpr ⟨hx, by rw [hg.symm]; exact hxa₀⟩)]
    have := hdeg a₀ (Finset.mem_of_mem_erase (hAsub ha₀A))
    omega
  have hAdeg2 : ∀ w ∈ A, w ≠ a₀ → (nbr g A w).card = 2 := by
    intro w hw hwa₀
    rw [nbr_eq_of_subset hAsub hAcl w hw]
    rw [nbr_erase]
    have hnot : x ∉ nbr g V w := by
      intro hm
      have hgw : g w x = 1 := (mem_nbr.mp hm).2
      have hgxw : g x w = 1 := by rw [hg.symm]; exact hgw
      have hwN : w ∈ nbr g V x := (mem_nbr).mpr ⟨Finset.mem_of_mem_erase (hAsub hw), hgxw⟩
      rw [hNx, Finset.mem_insert, Finset.mem_singleton] at hwN
      rcases hwN with rfl | rfl
      · exact hwa₀ rfl
      · exact (Finset.mem_filter.mp hb₀B).2 (Finset.mem_filter.mp hw).2
    rw [Finset.erase_eq_of_notMem hnot]
    exact hdeg w (Finset.mem_of_mem_erase (hAsub hw))
  exact no_pendant hg A.card A a₀ rfl ha₀A hAdeg hAdeg2

/-! ### A connected set of maximum degree two is a path or a cycle -/

theorem path_or_cycle_aux {n : ℕ} {g : Fin n → Fin n → ℤ} (hg : IsGraph g) :
    ∀ (m : ℕ) (V : Finset (Fin n)), V.card = m → V.Nonempty → connIn g V →
      (∀ v ∈ V, (nbr g V v).card ≤ 2) →
      ∃ (c : Comp) (e : Fin V.card → Fin n),
        (∀ a, e a ∈ V) ∧ Function.Injective e ∧
        c.Valid ∧ c.size = V.card ∧ c.key = keyOf g V ∧
        ∀ a b, g (e a) (e b) = compAdj c 0 a.val b.val := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V hcard hV hconn hdeg
    by_cases hm0 : m = 0
    · exfalso
      have := Finset.card_pos.mpr hV
      omega
    · by_cases hm1 : m = 1
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : V.card = 1)
        refine ⟨.path 1, fun _ => x, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _; simp [hx]
        · intro a b _; ext; omega
        · simp only [Comp.Valid, Comp.valid, decide_eq_true_eq]; omega
        · simp only [Comp.size]; omega
        · rw [keyOf_of_not_all_two]
          · simp only [Comp.key]; omega
          · refine ⟨x, by simp [hx], ?_⟩
            have : nbr g V x = ∅ := by simp [nbr, hx, hg.loopless]
            rw [this]; simp
        · intro a b
          have ha : a.val = 0 := by omega
          have hb : b.val = 0 := by omega
          rw [hg.loopless, ha, hb]
          simp [compAdj]
      · by_cases hpend : ∃ x ∈ V, (nbr g V x).card ≤ 1
        · obtain ⟨x, hxV, hxdeg⟩ := hpend
          obtain ⟨y₀, hy₀V, hy₀ne⟩ : ∃ y₀ ∈ V, y₀ ≠ x := by
            by_contra h
            push_neg at h
            have hsub : V ⊆ {x} := fun w hw => Finset.mem_singleton.mpr (h w hw)
            have := Finset.card_le_card hsub
            rw [Finset.card_singleton] at this
            omega
          obtain ⟨z, hz⟩ := exists_adj_of_reflTransGen (hconn x hxV y₀ hy₀V) hy₀ne.symm
          have hzN : z ∈ nbr g V x := (mem_nbr).mpr ⟨hz.2.1, hz.2.2⟩
          have hcard1 : (nbr g V x).card = 1 := by
            have := Finset.card_pos.mpr ⟨z, hzN⟩; omega
          obtain ⟨y, hyN⟩ := Finset.card_eq_one.mp hcard1
          have hy_mem : y ∈ nbr g V x := by rw [hyN]; exact Finset.mem_singleton_self y
          have hyV : y ∈ V := (mem_nbr.mp hy_mem).1
          have hxy : g x y = 1 := (mem_nbr.mp hy_mem).2
          have hyne : y ≠ x := fun h => by rw [h] at hxy; rw [hg.loopless] at hxy; omega
          set W := V.erase x
          have hWcard : W.card = m - 1 := by rw [Finset.card_erase_of_mem hxV, hcard]
          have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
          have hconnW : connIn g W := conn_erase_of_deg_le_one hg hxV hconn hxdeg
          have hdegW : ∀ v ∈ W, (nbr g W v).card ≤ 2 := fun v hv =>
            le_trans (Finset.card_le_card (nbr_mono (Finset.erase_subset x V) v))
              (hdeg v (Finset.mem_of_mem_erase hv))
          obtain ⟨c', e', he'W, he'inj, hc'val, hc'size, hc'key, he'adj⟩ :=
            ih (m - 1) (by omega) W hWcard hWne hconnW hdegW
          have hyW : y ∈ W := Finset.mem_erase.mpr ⟨hyne, hyV⟩
          have hxN : x ∈ nbr g V y :=
            (mem_nbr).mpr ⟨hxV, by rw [hg.symm]; exact hxy⟩
          have hnbrW1 : (nbr g W y).card ≤ 1 := by
            rw [nbr_erase, Finset.card_erase_of_mem hxN]
            have := hdeg y hyV; omega
          obtain ⟨j, hj⟩ := exists_preimage he'W he'inj rfl hyW
          have hc'path : c' = .path W.card := by
            cases c' with
            | path k =>
              have hk : k = W.card := by simpa [Comp.size] using hc'size
              rw [hk]
            | cycle k =>
              exfalso
              have hkW : k = W.card := by simpa [Comp.size] using hc'size
              have hk3 : 3 ≤ k := by
                simpa [Comp.Valid, Comp.valid] using hc'val
              rw [hkW] at he'adj
              have h2 := card_nbr_of_cycle he'W he'inj he'adj rfl (by omega : 3 ≤ W.card) j
              rw [hj] at h2
              omega
          have hk1 : 1 ≤ W.card := Finset.card_pos.mpr hWne
          have hj0 : j.val = 0 ∨ j.val = W.card - 1 := by
            by_contra h
            push_neg at h
            have hpos : 0 < j.val := by omega
            have hlt : j.val + 1 < W.card := by omega
            have h2 := card_nbr_of_path_interior he'W he'inj he'adj hc'path j hpos hlt
            rw [hj] at h2
            omega
          have he'adj' : ∀ a b, g (e' a) (e' b) = compAdj (.path W.card) 0 a.val b.val := by
            rw [hc'path] at he'adj; exact he'adj
          obtain ⟨e'', he''W, he''inj, he''adj, he''last⟩ : ∃ e'' : Fin W.card → Fin n,
              (∀ a, e'' a ∈ W) ∧ Function.Injective e'' ∧
              (∀ a b, g (e'' a) (e'' b) = compAdj (.path W.card) 0 a.val b.val) ∧
              (∀ i : Fin W.card, i.val = W.card - 1 → e'' i = y) := by
            rcases hj0 with hj0 | hj0
            · obtain ⟨e'', h1, h2, h3, h4⟩ := reverse_enum he'W he'inj he'adj' hk1
              refine ⟨e'', h1, h2, h3, ?_⟩
              intro i hi
              rw [h4 i hi, ← hj]
              exact (congrArg e' (fin_mk_eq j.isLt (by omega) hj0)).symm
            · refine ⟨e', he'W, he'inj, he'adj', ?_⟩
              intro i hi
              rw [← hj]
              exact congrArg e' (fin_mk_eq i.isLt (by omega) (by omega))
          have huniq : ∀ a : Fin W.card, a.val ≠ W.card - 1 → g x (e'' a) = 0 := by
            intro a ha
            rcases hg.binary x (e'' a) with h | h
            · exact h
            · exfalso
              have hN : e'' a ∈ nbr g V x :=
                (mem_nbr).mpr ⟨Finset.mem_of_mem_erase (he''W a), h⟩
              rw [hyN, Finset.mem_singleton] at hN
              have h1 : a = (⟨W.card - 1, by omega⟩ : Fin W.card) :=
                he''inj (hN.trans (he''last (⟨W.card - 1, by omega⟩ : Fin W.card) rfl).symm)
              exact ha (congrArg Fin.val h1)
          obtain ⟨eF, heFV, heFinj, heFadj⟩ := append_path hg (Finset.erase_subset x V)
            he''W he''inj he''adj hk1 hxV (Finset.notMem_erase x V)
            (by rw [he''last (⟨W.card - 1, by omega⟩ : Fin W.card) rfl]; exact hxy) huniq
          have hmk : m = W.card + 1 := by omega
          refine ⟨.path m, fun i => eF ⟨i.val, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro a; exact heFV _
          · intro a b h
            have h' := heFinj h
            simp only [Fin.ext_iff] at h'
            exact Fin.ext h'
          · simp only [Comp.Valid, Comp.valid, decide_eq_true_eq]; omega
          · simp only [Comp.size]; omega
          · rw [keyOf_of_not_all_two]
            · simp only [Comp.key]; omega
            · exact ⟨x, hxV, by omega⟩
          · intro a b
            dsimp only
            rw [heFadj]
            exact congrArg (fun t => compAdj (.path t) 0 a.val b.val) hmk.symm
        · have hdeg2 : ∀ v ∈ V, (nbr g V v).card = 2 := fun v hv => by
            have h1 := hdeg v hv
            have h2 : 2 ≤ (nbr g V v).card := by
              by_contra hc
              exact hpend ⟨v, hv, by omega⟩
            omega
          have hm3 : 3 ≤ m := by
            have := card_ge_three_of_all_two hg hV hdeg2; omega
          obtain ⟨x, hxV⟩ := hV
          obtain ⟨a, b, hab, hNx⟩ := Finset.card_eq_two.mp (hdeg2 x hxV)
          have haN : a ∈ nbr g V x := by rw [hNx]; simp
          have hbN : b ∈ nbr g V x := by rw [hNx]; simp
          have haV : a ∈ V := (mem_nbr.mp haN).1
          have hbV : b ∈ V := (mem_nbr.mp hbN).1
          have hxa : g x a = 1 := (mem_nbr.mp haN).2
          have hxb : g x b = 1 := (mem_nbr.mp hbN).2
          have hax : a ≠ x := fun h => by rw [h] at hxa; rw [hg.loopless] at hxa; omega
          have hbx : b ≠ x := fun h => by rw [h] at hxb; rw [hg.loopless] at hxb; omega
          set W := V.erase x
          have hWcard : W.card = m - 1 := by rw [Finset.card_erase_of_mem hxV, hcard]
          have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
          have hconnW : connIn g W := conn_erase_of_all_two hg hxV hconn hdeg2
          have hdegW : ∀ v ∈ W, (nbr g W v).card ≤ 2 := fun v hv =>
            le_trans (Finset.card_le_card (nbr_mono (Finset.erase_subset x V) v))
              (hdeg v (Finset.mem_of_mem_erase hv))
          obtain ⟨c', e', he'W, he'inj, hc'val, hc'size, hc'key, he'adj⟩ :=
            ih (m - 1) (by omega) W hWcard hWne hconnW hdegW
          have haW : a ∈ W := Finset.mem_erase.mpr ⟨hax, haV⟩
          have hbW : b ∈ W := Finset.mem_erase.mpr ⟨hbx, hbV⟩
          have haxN : x ∈ nbr g V a := (mem_nbr).mpr ⟨hxV, by rw [hg.symm]; exact hxa⟩
          have hbxN : x ∈ nbr g V b := (mem_nbr).mpr ⟨hxV, by rw [hg.symm]; exact hxb⟩
          have hnbrWa : (nbr g W a).card = 1 := by
            rw [nbr_erase, Finset.card_erase_of_mem haxN]
            have := hdeg2 a haV; omega
          have hnbrWb : (nbr g W b).card = 1 := by
            rw [nbr_erase, Finset.card_erase_of_mem hbxN]
            have := hdeg2 b hbV; omega
          have hc'path : c' = .path W.card := by
            cases c' with
            | path k =>
              have hk : k = W.card := by simpa [Comp.size] using hc'size
              rw [hk]
            | cycle k =>
              exfalso
              have hkW : k = W.card := by simpa [Comp.size] using hc'size
              have hk3 : 3 ≤ k := by
                simpa [Comp.Valid, Comp.valid] using hc'val
              rw [hkW] at he'adj
              obtain ⟨j, hj⟩ := exists_preimage he'W he'inj rfl haW
              have h2 := card_nbr_of_cycle he'W he'inj he'adj rfl (by omega : 3 ≤ W.card) j
              rw [hj] at h2
              omega
          have hk2 : 2 ≤ W.card := by omega
          obtain ⟨ja, hja⟩ := exists_preimage he'W he'inj rfl haW
          obtain ⟨jb, hjb⟩ := exists_preimage he'W he'inj rfl hbW
          have hja0 : ja.val = 0 ∨ ja.val = W.card - 1 := by
            by_contra h
            push_neg at h
            have hpos : 0 < ja.val := by omega
            have hlt : ja.val + 1 < W.card := by omega
            have h2 := card_nbr_of_path_interior he'W he'inj he'adj hc'path ja hpos hlt
            rw [hja] at h2
            omega
          have hjb0 : jb.val = 0 ∨ jb.val = W.card - 1 := by
            by_contra h
            push_neg at h
            have hpos : 0 < jb.val := by omega
            have hlt : jb.val + 1 < W.card := by omega
            have h2 := card_nbr_of_path_interior he'W he'inj he'adj hc'path jb hpos hlt
            rw [hjb] at h2
            omega
          have hajb : ja ≠ jb := fun h => hab (by rw [← hja, ← hjb, h])
          have hends : (ja.val = 0 ∧ jb.val = W.card - 1) ∨
              (ja.val = W.card - 1 ∧ jb.val = 0) := by
            rcases hja0 with h1 | h1 <;> rcases hjb0 with h2 | h2
            · exfalso; apply hajb; ext; omega
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exfalso; apply hajb; ext; omega
          have he'adj' : ∀ a b, g (e' a) (e' b) = compAdj (.path W.card) 0 a.val b.val := by
            rw [hc'path] at he'adj; exact he'adj
          have hfirst : g x (e' ⟨0, by omega⟩) = 1 := by
            rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have : e' ⟨0, by omega⟩ = e' ja := congrArg e' (fin_mk_eq _ _ (by omega))
              rw [this, hja]; exact hxa
            · have : e' ⟨0, by omega⟩ = e' jb := congrArg e' (fin_mk_eq _ _ (by omega))
              rw [this, hjb]; exact hxb
          have hlast : g x (e' ⟨W.card - 1, by omega⟩) = 1 := by
            rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have : e' ⟨W.card - 1, by omega⟩ = e' jb :=
                congrArg e' (fin_mk_eq _ _ (by omega))
              rw [this, hjb]; exact hxb
            · have : e' ⟨W.card - 1, by omega⟩ = e' ja :=
                congrArg e' (fin_mk_eq _ _ (by omega))
              rw [this, hja]; exact hxa
          have huniq : ∀ c : Fin W.card, c.val ≠ 0 → c.val ≠ W.card - 1 → g x (e' c) = 0 := by
            intro c hc0 hck
            rcases hg.binary x (e' c) with h | h
            · exact h
            · exfalso
              have hN : e' c ∈ nbr g V x :=
                (mem_nbr).mpr ⟨Finset.mem_of_mem_erase (he'W c), h⟩
              rw [hNx, Finset.mem_insert, Finset.mem_singleton] at hN
              rcases hN with hN | hN
              · have h1 : c = ja := he'inj (hN.trans hja.symm)
                rw [h1] at hc0 hck
                rcases hja0 with h2 | h2
                · exact hc0 h2
                · exact hck h2
              · have h1 : c = jb := he'inj (hN.trans hjb.symm)
                rw [h1] at hc0 hck
                rcases hjb0 with h2 | h2
                · exact hc0 h2
                · exact hck h2
          obtain ⟨eF, heFV, heFinj, heFadj⟩ := append_cycle hg (Finset.erase_subset x V)
            he'W he'inj he'adj' hk2 hxV (Finset.notMem_erase x V) hfirst hlast huniq
          have hmk : m = W.card + 1 := by omega
          refine ⟨.cycle m, fun i => eF ⟨i.val, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro a; exact heFV _
          · intro a b h
            have h' := heFinj h
            simp only [Fin.ext_iff] at h'
            exact Fin.ext h'
          · simp only [Comp.Valid, Comp.valid, decide_eq_true_eq]; omega
          · simp only [Comp.size]; omega
          · rw [keyOf_of_all_two hdeg2]
            simp only [Comp.key]; omega
          · intro a b
            dsimp only
            rw [heFadj]
            exact congrArg (fun t => compAdj (.cycle t) 0 a.val b.val) hmk.symm

/-- **A connected set of maximum degree two is a path or a cycle.** -/
theorem path_or_cycle {n : ℕ} {g : Fin n → Fin n → ℤ} (hg : IsGraph g)
    (V : Finset (Fin n)) (hV : V.Nonempty) (hconn : connIn g V)
    (hdeg : ∀ v ∈ V, (nbr g V v).card ≤ 2) :
    ∃ (c : Comp) (e : Fin V.card → Fin n),
      (∀ a, e a ∈ V) ∧ Function.Injective e ∧
      c.Valid ∧ c.size = V.card ∧ c.key = keyOf g V ∧
      ∀ a b, g (e a) (e b) = compAdj c 0 a.val b.val :=
  path_or_cycle_aux hg V.card V rfl hV hconn hdeg

/-! ### Assembling the components in canonical order -/

open Classical in
/-- The candidate components of `V`: nonempty subsets that are closed in `V` and
connected. -/
noncomputable def components {n : ℕ} (g : Fin n → Fin n → ℤ) (V : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun W => W.Nonempty ∧ W ⊆ V ∧ closedIn g V W ∧ connIn g W)

theorem closedIn_sdiff {n : ℕ} {g : Fin n → Fin n → ℤ} (hg : IsGraph g)
    {V V₀ : Finset (Fin n)} (hV₀ : V₀ ⊆ V) (hc : closedIn g V V₀) :
    closedIn g V (V \ V₀) := by
  intro v hv w hw hvw
  obtain ⟨hvV, hvV₀⟩ := Finset.mem_sdiff.mp hv
  refine Finset.mem_sdiff.mpr ⟨hw, fun hwV₀ => hvV₀ ?_⟩
  exact hc w hwV₀ v hvV (by rw [hg.symm]; exact hvw)

theorem no_edge_between {n : ℕ} {g : Fin n → Fin n → ℤ} (hg : IsGraph g)
    {V V₀ : Finset (Fin n)} (hV₀ : V₀ ⊆ V) (hc : closedIn g V V₀)
    {u w : Fin n} (hu : u ∈ V₀) (hw : w ∈ V \ V₀) : g u w = 0 := by
  rcases hg.binary u w with h | h
  · exact h
  · exfalso
    exact (Finset.mem_sdiff.mp hw).2 (hc u hu w (Finset.mem_sdiff.mp hw).1 h)

theorem profile_of_graph_aux {n : ℕ} {g : Fin n → Fin n → ℤ} (hg : IsGraph g) :
    ∀ (m : ℕ) (V : Finset (Fin n)) (lo : Comp), V.card = m →
      (∀ v ∈ V, (nbr g V v).card ≤ 2) →
      (∀ W : Finset (Fin n), W.Nonempty → W ⊆ V → closedIn g V W → connIn g W →
        lo.key ≤ keyOf g W) →
      ∃ (cs : List Comp) (e : Fin V.card → Fin n),
        (∀ a, e a ∈ V) ∧ Function.Injective e ∧
        cs.Pairwise (fun a b => a.key ≤ b.key) ∧ (∀ c ∈ cs, c.Valid) ∧
        (∀ c ∈ cs, lo.key ≤ c.key) ∧ totalSize cs = V.card ∧
        ∀ a b, g (e a) (e b) = canonAdjAux cs 0 a.val b.val := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V lo hcard hdeg hlo
    by_cases hm0 : m = 0
    · refine ⟨[], fun a => absurd a.isLt (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a; exact absurd a.isLt (by omega)
      · intro a; exact absurd a.isLt (by omega)
      · exact List.Pairwise.nil
      · intro c hc; exact absurd hc (List.not_mem_nil)
      · intro c hc; exact absurd hc (List.not_mem_nil)
      · simp only [totalSize_nil]; omega
      · intro a; exact absurd a.isLt (by omega)
    · classical
      have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hVne
      let C : Finset (Fin n) := V.filter (fun w => Relation.ReflTransGen (adjIn g V) u w)
      have hCne : C.Nonempty := by
        refine ⟨u, ?_⟩
        simp only [C, Finset.mem_filter]
        exact ⟨hu, .refl⟩
      have hCsub : C ⊆ V := Finset.filter_subset _ V
      have hCclosed : closedIn g V C := by
        intro v hv w hw hvw
        simp only [C, Finset.mem_filter] at hv ⊢
        exact ⟨hw, hv.2.tail ⟨hv.1, hw, hvw⟩⟩
      have memC : ∀ y, Relation.ReflTransGen (adjIn g V) u y → y ∈ C := by
        intro y hy
        induction hy with
        | refl =>
          simp only [C, Finset.mem_filter]
          exact ⟨hu, .refl⟩
        | @tail a b hwalk hab _ =>
          simp only [C, Finset.mem_filter]
          exact ⟨hab.2.1, hwalk.tail hab⟩
      have toC : ∀ y, Relation.ReflTransGen (adjIn g V) u y →
          Relation.ReflTransGen (adjIn g C) u y := by
        intro y hy
        induction hy with
        | refl => exact .refl
        | @tail a b hwalk hab ih =>
          exact ih.tail ⟨memC a hwalk, memC b (hwalk.tail hab), hab.2.2⟩
      have hCconn : connIn g C := by
        intro a ha b hb
        simp only [C, Finset.mem_filter] at ha hb
        exact (reflTransGen_symm (fun p q (h : adjIn g C p q) => adjIn_symm hg h)
          (toC a ha.2)).trans (toC b hb.2)
      have hCmem : C ∈ components g V :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCne, hCsub, hCclosed, hCconn⟩
      obtain ⟨V₀, hV₀mem, hV₀min⟩ :=
        Finset.exists_min_image (components g V) (keyOf g) ⟨C, hCmem⟩
      obtain ⟨hV₀ne, hV₀sub, hV₀closed, hV₀conn⟩ := (Finset.mem_filter.mp hV₀mem).2
      have hdeg₀ : ∀ v ∈ V₀, (nbr g V₀ v).card ≤ 2 := fun v hv =>
        le_trans (Finset.card_le_card (nbr_mono hV₀sub v)) (hdeg v (hV₀sub hv))
      obtain ⟨c, e₀, he₀V, he₀inj, hcval, hcsize, hckey, he₀adj⟩ :=
        path_or_cycle hg V₀ hV₀ne hV₀conn hdeg₀
      set W := V \ V₀
      have hWcard : W.card = m - V₀.card := by
        rw [Finset.card_sdiff_of_subset hV₀sub, hcard]
      have hWm : W.card < m := by
        have := Finset.card_pos.mpr hV₀ne; omega
      have hdegW : ∀ v ∈ W, (nbr g W v).card ≤ 2 := fun v hv =>
        le_trans (Finset.card_le_card (nbr_mono Finset.sdiff_subset v))
          (hdeg v (Finset.mem_sdiff.mp hv).1)
      have hlo' : ∀ W' : Finset (Fin n), W'.Nonempty → W' ⊆ W → closedIn g W W' →
          connIn g W' → c.key ≤ keyOf g W' := by
        intro W' hW'ne hW'sub hW'cl hW'conn
        have hW'subV : W' ⊆ V := Finset.Subset.trans hW'sub Finset.sdiff_subset
        have hW'clV : closedIn g V W' := by
          intro v hv w hw hvw
          have hvW : v ∈ W := hW'sub hv
          have hvV₀ : v ∉ V₀ := (Finset.mem_sdiff.mp hvW).2
          have hwW : w ∈ W := by
            by_contra h
            have hwV₀ : w ∈ V₀ := by
              by_contra h2
              exact h (Finset.mem_sdiff.mpr ⟨hw, h2⟩)
            exact hvV₀ (hV₀closed w hwV₀ v (hW'subV hv) (by rw [hg.symm]; exact hvw))
          exact hW'cl v hv w hwW hvw
        have hW'mem : W' ∈ components g V :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW'ne, hW'subV, hW'clV, hW'conn⟩
        have h1 := hV₀min W' hW'mem
        rw [← hckey] at h1
        exact h1
      obtain ⟨cs', e', he'W, he'inj, hcs'can, hcs'val, hcs'min, hcs'size, he'adj⟩ :=
        ih (m - V₀.card) (by have := Finset.card_pos.mpr hV₀ne; omega) W c hWcard hdegW hlo'
      have hVcard : V.card = V₀.card + W.card := by
        have := Finset.card_le_card hV₀sub
        rw [hcard, hWcard]; omega
      let e : Fin V.card → Fin n := fun i =>
        if h : i.val < V₀.card then e₀ ⟨i.val, h⟩ else e' ⟨i.val - V₀.card, by omega⟩
      have heV : ∀ a, e a ∈ V := by
        intro a
        by_cases h : a.val < V₀.card
        · simp only [e, dif_pos h]; exact hV₀sub (he₀V _)
        · simp only [e, dif_neg h]; exact (Finset.mem_sdiff.mp (he'W _)).1
      have heinj : Function.Injective e := by
        intro a b hab
        by_cases ha : a.val < V₀.card <;> by_cases hb : b.val < V₀.card
        · simp only [e, dif_pos ha, dif_pos hb] at hab
          have h' := he₀inj hab
          simp only [Fin.ext_iff] at h'
          exact Fin.ext h'
        · simp only [e, dif_pos ha, dif_neg hb] at hab
          exfalso
          have h1 : e₀ ⟨a.val, ha⟩ ∈ V₀ := he₀V _
          have h2 : e' ⟨b.val - V₀.card, by omega⟩ ∈ W := he'W _
          exact (Finset.mem_sdiff.mp h2).2 (hab ▸ h1)
        · simp only [e, dif_neg ha, dif_pos hb] at hab
          exfalso
          have h1 : e₀ ⟨b.val, hb⟩ ∈ V₀ := he₀V _
          have h2 : e' ⟨a.val - V₀.card, by omega⟩ ∈ W := he'W _
          exact (Finset.mem_sdiff.mp h2).2 (hab.symm ▸ h1)
        · simp only [e, dif_neg ha, dif_neg hb] at hab
          have h' := he'inj hab
          simp only [Fin.ext_iff] at h'
          exact Fin.ext (by omega)
      refine ⟨c :: cs', e, heV, heinj, ?_, ?_, ?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨fun b hb => hcs'min b hb, hcs'can⟩
      · intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hcval
        · exact hcs'val c' hc'
      · intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · rw [hckey]
          exact hlo V₀ hV₀ne hV₀sub hV₀closed hV₀conn
        · have h1 : lo.key ≤ c.key := by
            rw [hckey]
            exact hlo V₀ hV₀ne hV₀sub hV₀closed hV₀conn
          exact le_trans h1 (hcs'min c' hc')
      · simp only [totalSize_cons, hcsize, hcs'size]; omega
      · intro a b
        by_cases ha : a.val < V₀.card <;> by_cases hb : b.val < V₀.card
        · simp only [e, dif_pos ha, dif_pos hb]
          rw [he₀adj]
          simp only [canonAdjAux, Nat.zero_add, hcsize]
          rw [canonAdjAux_eq_zero_of_lt cs' V₀.card a.val b.val (Or.inl ha)]
          exact (max_eq_left_of_zero (compAdj_eq_zero_or_one c 0 a.val b.val) rfl).symm
        · simp only [e, dif_pos ha, dif_neg hb]
          have hno : g (e₀ ⟨a.val, ha⟩) (e' ⟨b.val - V₀.card, by omega⟩) = 0 :=
            no_edge_between hg hV₀sub hV₀closed (he₀V _) (he'W _)
          rw [hno]
          simp only [canonAdjAux, Nat.zero_add, hcsize]
          rw [compAdj_eq_zero_of_ge c 0 a.val b.val (Or.inr (by omega)),
              canonAdjAux_eq_zero_of_lt cs' V₀.card a.val b.val (Or.inl ha)]
          simp
        · simp only [e, dif_neg ha, dif_pos hb]
          have hno : g (e' ⟨a.val - V₀.card, by omega⟩) (e₀ ⟨b.val, hb⟩) = 0 := by
            rw [hg.symm]
            exact no_edge_between hg hV₀sub hV₀closed (he₀V _) (he'W _)
          rw [hno]
          simp only [canonAdjAux, Nat.zero_add, hcsize]
          rw [compAdj_eq_zero_of_ge c 0 a.val b.val (Or.inl (by omega)),
              canonAdjAux_eq_zero_of_lt cs' V₀.card a.val b.val (Or.inr hb)]
          simp
        · simp only [e, dif_neg ha, dif_neg hb]
          rw [he'adj]
          simp only [canonAdjAux, Nat.zero_add, hcsize]
          rw [compAdj_eq_zero_of_ge c 0 a.val b.val (Or.inl (by omega)),
              canonAdjAux_shift cs' V₀.card a.val b.val (by omega) (by omega)]
          exact (max_eq_right_of_zero rfl
            (canonAdjAux_eq_zero_or_one cs' 0 (a.val - V₀.card) (b.val - V₀.card))).symm

/-- **A graph of maximum degree two is labeled by a canonical profile.** -/
theorem profile_of_graph {n : ℕ} {g : Fin n → Fin n → ℤ} (hg : IsGraph g)
    (V : Finset (Fin n)) (hdeg : ∀ v ∈ V, (nbr g V v).card ≤ 2) :
    ∃ (cs : List Comp) (e : Fin V.card → Fin n),
      (∀ a, e a ∈ V) ∧ Function.Injective e ∧
      cs.Pairwise (fun a b => a.key ≤ b.key) ∧ (∀ c ∈ cs, c.Valid) ∧
      totalSize cs = V.card ∧
      ∀ a b, g (e a) (e b) = canonAdjAux cs 0 a.val b.val := by
  have hlo : ∀ W : Finset (Fin n), W.Nonempty → W ⊆ V → closedIn g V W → connIn g W →
      (Comp.path 1).key ≤ keyOf g W := by
    intro W hWne _ _ _
    have h1 := Finset.card_pos.mpr hWne
    simp only [Comp.key]
    unfold keyOf
    split_ifs <;> omega
  obtain ⟨cs, e, heV, heinj, hcan, hval, _, hsize, hadj⟩ :=
    profile_of_graph_aux hg V.card V (Comp.path 1) rfl hdeg hlo
  exact ⟨cs, e, heV, heinj, hcan, hval, hsize, hadj⟩

/-! ### The classification -/

theorem isGraph_of_avoiding {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A) : IsGraph A :=
  ⟨h.symm, h.loopless, h.binary⟩

/-- **The classification.**  Every rooted red neighbourhood of size `d ≥ 1` is
labeled by one of the canonical profiles of `profiles d`. -/
theorem profileCoverage_of_red {d : ℕ} (hd : 1 ≤ d)
    {A : Fin 25 → Fin 25 → ℤ} {v : Fin 25} {S : Finset (Fin 25)}
    (hA : Avoiding 2 9 A) (hred : ∀ x ∈ S, A v x = 1) (hcard : S.card = d) :
    ∃ (cs : List Comp) (φ : Fin 25 → Fin d), cs ∈ profiles d ∧ ProfileLabeling A S d cs φ := by
  have hg : IsGraph A := isGraph_of_avoiding hA
  have hdeg : ∀ u ∈ S, (nbr A S u).card ≤ 2 := by
    intro u hu
    have h1 : ((nbr A S u).card : ℤ) = dH A S u := by
      unfold nbr dH
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rcases hA.binary u w with h | h <;> simp [h]
    have h2 := dH_le_two hA hu hred
    omega
  obtain ⟨cs, e, heS, heinj, hcan, hval, hsize, hadj⟩ := profile_of_graph hg S hdeg
  have hmem : cs ∈ profiles d :=
    mem_profiles_iff.mpr ⟨hcan, hval, by omega⟩
  have hds : d = S.card := hcard.symm
  let es : Fin d → Fin 25 := fun i => e (Fin.cast hds i)
  have hesS : ∀ i, es i ∈ S := fun i => heS _
  have hesinj : Function.Injective es := fun a b h => by
    have h' : Fin.cast hds a = Fin.cast hds b := heinj h
    exact Fin.val_injective (by simpa using congrArg Fin.val h')
  have himg : Finset.image es Finset.univ = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact hesS i
    · rw [Finset.card_image_of_injective _ hesinj, Finset.card_fin, hcard]
  let f : Fin d → S := fun i => ⟨es i, hesS i⟩
  have hfinj : Function.Injective f := fun a b h => hesinj (congrArg Subtype.val h)
  have hfsurj : Function.Surjective f := by
    intro ⟨u, hu⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (himg ▸ hu)
    exact ⟨i, rfl⟩
  let sig : Fin d ≃ S := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  let phi : Fin 25 → Fin d := fun u => if h : u ∈ S then sig.symm ⟨u, h⟩ else ⟨0, hd⟩
  refine ⟨cs, phi, hmem, ⟨hcard, ?_, ?_, ?_⟩⟩
  · intro u hu w hw h
    have h' : (⟨u, hu⟩ : S) = ⟨w, hw⟩ := by
      apply sig.symm.injective
      simpa only [phi, dif_pos hu, dif_pos hw] using h
    exact congrArg Subtype.val h'
  · intro y
    refine ⟨es y, hesS y, ?_⟩
    simp only [phi, dif_pos (hesS y)]
    have hsig : (⟨es y, hesS y⟩ : S) = sig y := rfl
    rw [hsig, Equiv.symm_apply_apply]
  · intro u hu w hw
    have h3 : ∀ i j : Fin d, A (es i) (es j) = canonAdj d cs i j := fun i j =>
      hadj (Fin.cast hds i) (Fin.cast hds j)
    have h1 : u = es (sig.symm ⟨u, hu⟩) :=
      (congrArg Subtype.val (Equiv.apply_symm_apply sig ⟨u, hu⟩)).symm
    have h2 : w = es (sig.symm ⟨w, hw⟩) :=
      (congrArg Subtype.val (Equiv.apply_symm_apply sig ⟨w, hw⟩)).symm
    have hp1 : phi u = sig.symm ⟨u, hu⟩ := dif_pos hu
    have hp2 : phi w = sig.symm ⟨w, hw⟩ := dif_pos hw
    rw [hp1, hp2]
    conv_lhs => rw [h1, h2]
    rw [h3]

theorem profileCoverage {d : ℕ} (hd : 1 ≤ d) : ProfileCoverage d := by
  intro A v S T hA hroot hcard
  exact profileCoverage_of_red hd hA hroot.red_in_S hcard

/-- **Assembly.**  `maximum_degree_le_ten` with the classification discharged: the
only remaining inputs are the per-profile certificate data for degrees 12 and 11. -/
theorem maximum_degree_le_ten_of_profile_certificates
    (cert12 : ∀ cs ∈ profiles 12,
      InternalExcludedCanon 12 cs ∨ HandExcludedCanon 12 cs ∨ CanonicalSeparating 12 cs 12)
    (cert11 : ∀ cs ∈ profiles 11,
      InternalExcludedCanon 11 cs ∨ HandExcludedCanon 11 cs ∨ CanonicalSeparating 11 cs 13) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≤ 10 :=
  BookRamseyProfileTransport.maximum_degree_le_ten_of_profile_coverage
    (profileCoverage (d := 12) (by decide)) cert12
    (profileCoverage (d := 11) (by decide)) cert11

end LeapsInBounds.Proofs.BookRamseyProfileCoverage
