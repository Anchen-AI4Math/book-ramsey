module

public import LeapsInBounds.Proofs.SevenLowEncoding

@[expose] public section

/-!
# From low-graph degree data to the fifteen-bit code

`SevenLowCodes.classify` classifies *codes*.  The graph side of the 109-edge branch does not
start with a code: it starts with the seven degree-eight vertices of `A`, their induced red
graph, and the facts proved in `BookRamseyMaxNine` — internal degrees `3,3,3,3,3,3,4` and
exactly two common red neighbours for every distinct low pair.

This module supplies the finite part of that bridge.  `adjF` reads a seven-vertex graph from
a stored adjacency function on `{0,…,5}` together with the paper's labelling convention
(the unique internal-degree-four vertex is `6`, adjacent exactly to `0,1,2,3`).  The two
theorems say that if `adjF` has the degree sequence and the codegree bound, then the
fifteen-bit `codeOf f` satisfies `validCode`, and hence `classify` applies.

Nothing here is a certificate and nothing is decided by reflection: the only computation is
`adj7_codeOf`, the already proved correctness of the encoding.  The graph-side task is now
reduced to producing `f` and proving `hdeg` / `hcodeg` from `A`.
-/

namespace LeapsInBounds.Proofs.SevenLowGraphBridge

open LeapsInBounds.Proofs.SevenLowCodes

/-- The seven-vertex low graph read from a stored adjacency function `f` on `{0,…,5}`.
Vertex `6` is adjacent exactly to `0,1,2,3`; the other entries come from `f` in the order
`(min i j, max i j)`, so no symmetry hypothesis about `f` is needed. -/
def adjF (f : Nat → Nat → Bool) (i j : Nat) : Bool :=
  if i = j then false
  else if i = 6 then decide (j < 4)
  else if j = 6 then decide (i < 4)
  else f (min i j) (max i j)

/-- Internal degree of `v` in `adjF`. -/
def degF (f : Nat → Nat → Bool) (v : Nat) : Nat :=
  (List.range 7).countP (fun u => adjF f v u)

/-- Number of common neighbours of `i` and `j` in `adjF`. -/
def codegF (f : Nat → Nat → Bool) (i j : Nat) : Nat :=
  (List.range 7).countP (fun k => adjF f i k && adjF f j k)

/-- Reading the code back is the same graph as `adjF` on `{0,…,6}`. -/
theorem adj7_codeOf_eq_adjF (f : Nat → Nat → Bool) {i j : Nat}
    (hi : i < 7) (hj : j < 7) : adj7 (codeOf f) i j = adjF f i j := by
  by_cases hij : i = j
  · subst j
    simp [adj7, adjF]
  · by_cases hi6 : i = 6
    · subst i
      simp [adj7, adjF, hij]
    · by_cases hj6 : j = 6
      · subst j
        simp [adj7, adjF, hij]
      · have hi6' : i < 6 := by omega
        have hj6' : j < 6 := by omega
        have henc := adj7_codeOf f hij hi6' hj6'
        simp only [adjF, if_neg hij, if_neg hi6, if_neg hj6]
        exact henc

/-- Degrees agree. -/
theorem deg7_codeOf (f : Nat → Nat → Bool) {v : Nat} (hv : v < 7) :
    deg7 (codeOf f) v = degF f v := by
  unfold deg7 degF
  apply List.countP_congr
  intro u hu
  have hu7 : u < 7 := List.mem_range.mp hu
  rw [adj7_codeOf_eq_adjF f hv hu7]

/-- Codegrees agree. -/
theorem codeg7_codeOf (f : Nat → Nat → Bool) {i j : Nat} (hi : i < 7) (hj : j < 7) :
    codeg7 (codeOf f) i j = codegF f i j := by
  unfold codeg7 codegF
  apply List.countP_congr
  intro k hk
  have hk7 : k < 7 := List.mem_range.mp hk
  rw [adj7_codeOf_eq_adjF f hi hk7, adj7_codeOf_eq_adjF f hj hk7]

/-- **Degree sequence `3^6,4` and codegree bound `2` give a valid code.**

The two hypotheses are exactly what `BookRamseyMaxNine` proves for the induced graph on the
seven low vertices, once the unique internal-degree-four vertex has been named `6`. -/
theorem validCode_of_low_graph (f : Nat → Nat → Bool)
    (hdeg : ∀ v, v < 7 → degF f v = if v = 6 then 4 else 3)
    (hcodeg : ∀ i j, i < 7 → j < 7 → i < j → codegF f i j ≤ 2) :
    validCode (codeOf f) = true := by
  unfold validCode
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro v hv
    have hv7 : v < 7 := List.mem_range.mp hv
    rw [deg7_codeOf f hv7, hdeg v hv7]
    simp
  · apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    have hi7 : i < 7 := List.mem_range.mp hi
    have hj7 : j < 7 := List.mem_range.mp hj
    by_cases hij : i < j
    · have hle := hcodeg i j hi7 hj7 hij
      have heq := codeg7_codeOf f hi7 hj7
      rw [heq]
      simp [hij, hle]
    · simp [hij]

/-- **Every low graph with that profile normalises to one of the three canonical graphs.** -/
theorem exists_canonical_of_low_graph (f : Nat → Nat → Bool)
    (hdeg : ∀ v, v < 7 → degF f v = if v = 6 then 4 else 3)
    (hcodeg : ∀ i j, i < 7 → j < 7 → i < j → codegF f i j ≤ 2) :
    ∃ (k : Nat) (p : List Nat), k < 3 ∧ p ∈ perms48 ∧
      ∀ i, i < 7 → ∀ j, j < 7 → relabel p (codeOf f) i j = canonAdj k i j :=
  classify (codeOf f) (length_codeOf f)
    (validCode_of_low_graph f hdeg hcodeg)

end LeapsInBounds.Proofs.SevenLowGraphBridge
