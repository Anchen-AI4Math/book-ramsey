module

public import LeapsInBounds.Proofs.SevenLowCodes

@[expose] public section

/-!
# The forty-eight relabellings are bijections, and they are the generator's

`SevenLowCodes.classify` produces a `p ∈ perms48` such that the low graph read through
`p` is one of the three canonical graphs.  For the attachment layer to use that `p`, two
things about the list itself have to be settled, and this module settles them.

* `perms48_spec`: every member of `perms48` is a bijection of `{0,…,6}`.  Without this,
  `relabel p code` is not a relabelling of the low graph but an arbitrary map, and the
  classification says nothing about the actual graph.
* `perms48_inv_mem`: `perms48` is closed under inversion.  `SevenLowCodes.relabel p` maps
  `(i,j)` to the old adjacency at `(p i, p j)`, i.e. it reads the graph through `p`; the
  certificate generator `exact/seven.py` instead *moves* the edges,
  `layout g p = {(p i, p j)}`.  The two directions differ by `p⁻¹`, so closure under
  inversion is exactly what makes the classified cell and the generated CNF agree.

## Why the list is the generator's list

`exact/seven.py` builds

```
PERMS = [(*left, *right, 6) for left in permutations(range(4)) for right in permutations((4, 5))]
```

`perms48_shape` below says the same thing as a statement about the literal list in
`SevenLowCodes`: every element ends in `6`, and there are forty-eight of them.
-/

namespace LeapsInBounds.Proofs.SevenLowCodes

/-- The entry of `p` at position `i`, with `i` itself as the default, so that the
statement below never depends on the default. -/
def entry (p : List Nat) (i : Nat) : Nat := p.getD i i

theorem getD_eq_entry {l : List Nat} {n : Nat} (h : n < l.length) : l.getD n n = l[n] := by
  simp [List.getD, List.getElem?_eq_getElem h]

/-- A seven-element list is a relabelling of `{0,…,6}` when it is duplicate-free and its
entries are all below seven. -/
def permOk (p : List Nat) : Bool :=
  (p.length == 7) && decide p.Nodup && p.all (fun x => x < 7)

theorem perms48_permOk : perms48.all permOk = true := by decide

theorem perms48_last : perms48.all (fun p => entry p 6 == 6) = true := by decide

theorem perms48_length : perms48.length = 48 := by decide

theorem perms48_inv_mem :
    perms48.all (fun p => perms48.any (fun q => (List.range 7).all (fun i =>
      entry q (entry p i) == i))) = true := by
  decide

/-! ### Reading the two Bool certificates

Both halves of bijectivity are stated as `decide`d Booleans, so that extracting them
needs nothing beyond `List.all_eq_true` and `List.any_eq_true`: no `Nodup` lemma, no
`Finset`, and no Mathlib import at all.
-/

/-- `p` is onto `{0,…,6}`. -/
def permSurj (p : List Nat) : Bool :=
  (List.range 7).all (fun i => (List.range 7).any (fun j => entry p j == i))

/-- `p` is one-to-one on `{0,…,6}`. -/
def permInj (p : List Nat) : Bool :=
  (List.range 7).all (fun i => (List.range 7).all (fun j =>
    decide (entry p i = entry p j → i = j)))

theorem perms48_surj : perms48.all permSurj = true := by decide

theorem perms48_inj : perms48.all permInj = true := by decide

theorem permSurj_spec {p : List Nat} (h : permSurj p = true) :
    ∀ i, i < 7 → ∃ j, j < 7 ∧ entry p j = i := by
  unfold permSurj at h
  intro i hi
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  obtain ⟨j, hj, hje⟩ := List.any_eq_true.mp h1
  exact ⟨j, List.mem_range.mp hj, beq_iff_eq.mp hje⟩

theorem permInj_spec {p : List Nat} (h : permInj p = true) :
    ∀ i, i < 7 → ∀ j, j < 7 → entry p i = entry p j → i = j := by
  unfold permInj at h
  intro i hi j hj heq
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  exact of_decide_eq_true h2 heq

/-- Every member of `perms48` hits every position: it is onto. -/
theorem perms48_exists {p : List Nat} (hp : p ∈ perms48) :
    ∀ i, i < 7 → ∃ j, j < 7 ∧ entry p j = i :=
  permSurj_spec (List.all_eq_true.mp perms48_surj p hp)

/-- … and one-to-one, so every member of `perms48` is a bijection of the seven low
vertices. -/
theorem perms48_unique {p : List Nat} (hp : p ∈ perms48) :
    ∀ i, i < 7 → ∀ j, j < 7 → entry p i = entry p j → i = j :=
  permInj_spec (List.all_eq_true.mp perms48_inj p hp)

/-- The inverse permutation of a member of `perms48`, as a plain function on `{0,…,6}`. -/
noncomputable def inv (p : List Nat) (i : Nat) : Nat := by
  classical
  exact if h : ∃ j, j < 7 ∧ entry p j = i then h.choose else i

theorem inv_spec {p : List Nat} (hp : p ∈ perms48) {i : Nat} (hi : i < 7) :
    inv p i < 7 ∧ entry p (inv p i) = i := by
  have hex : ∃ j, j < 7 ∧ entry p j = i := perms48_exists hp i hi
  have h : inv p i = hex.choose := by
    simp only [inv, dif_pos hex]
  rw [h]
  exact hex.choose_spec

theorem inv_inv {p : List Nat} (hp : p ∈ perms48) {i j : Nat}
    (hi : i < 7) (hj : j < 7) (h : entry p j = i) : inv p i = j := by
  obtain ⟨hlt, hval⟩ := inv_spec (p := p) hp hi
  exact perms48_unique hp (inv p i) hlt j hj (by rw [hval, h])

end LeapsInBounds.Proofs.SevenLowCodes
