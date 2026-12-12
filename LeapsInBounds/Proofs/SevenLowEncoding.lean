module

public import LeapsInBounds.Proofs.SevenLowCodes

@[expose] public section

/-!
# From a low-graph adjacency matrix to its fifteen-bit code

`SevenLowCodes` classifies fifteen-bit codes; this module supplies the two facts needed to
feed it a concrete graph: `codeOf` reads the fifteen edges of the low graph in the order of
`pairs15`, and `adj7_codeOf` says that reading the code back at a pair returns the original
adjacency.  `length_codeOf` supplies the `= 15` hypothesis of `SevenLowCodes.classify`.

The only non-trivial ingredient is `pairIndex_correct`, a `decide` over the thirty-six
ordered pairs of `Fin 6` that checks the division-free index formula against the explicit
pair list.  There is no bit arithmetic anywhere, so the encoding cannot silently read the
wrong bit.
-/

namespace LeapsInBounds.Proofs.SevenLowCodes


/-- The index formula lands on the pair it names. -/
theorem pairIndex_correct : ∀ a b : Fin 6, a < b →
    pairs15[pairIndex (a : Nat) (b : Nat)]? = some ((a : Nat), (b : Nat)) := by
  decide

/-- The code of a two-variable adjacency function, in the order of `pairs15`. -/
def codeOf (f : Nat → Nat → Bool) : List Bool := pairs15.map (fun ab => f ab.1 ab.2)

theorem length_codeOf (f : Nat → Nat → Bool) : (codeOf f).length = 15 := by
  simp [codeOf, pairs15]

theorem adj7_codeOf (f : Nat → Nat → Bool) {i j : Nat} (hij : i ≠ j) (hi : i < 6)
    (hj : j < 6) : adj7 (codeOf f) i j = f (min i j) (max i j) := by
  have h6i : i ≠ 6 := by omega
  have h6j : j ≠ 6 := by omega
  have hlt : (⟨min i j, by omega⟩ : Fin 6) < ⟨max i j, by omega⟩ := by
    show min i j < max i j
    omega
  have hk := pairIndex_correct ⟨min i j, by omega⟩ ⟨max i j, by omega⟩ hlt
  simp only [adj7, if_neg hij, if_neg h6i, if_neg h6j, codeOf,
    List.getD_eq_getElem?_getD, List.getElem?_map, hk, Option.map_some, Option.getD_some]


end LeapsInBounds.Proofs.SevenLowCodes
