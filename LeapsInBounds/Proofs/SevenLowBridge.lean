module

public import LeapsInBounds.Proofs.SevenLowCells
public import LeapsInBounds.Proofs.SevenLowAssign
public import LeapsInBounds.Proofs.BookRamseyUpper25

@[expose] public section

/-!
# The one graph-side obligation left for `exclude_109`

`SevenLowCells.cellCNF_unsat` proves, from the nineteen archived LRAT certificates with no
hypothesis left, that every one of the nineteen cell formulas is unsatisfiable.  The step that
is still missing on the way to `MaxNineFamilyCertificates.exclude_109` is not a certificate
step: it is the paper's normalisation.  A graph in the 109-edge branch has to name the cell it
normalises to, carry the seven-low-vertex classification, and produce from its own red edges a
satisfying assignment of that cell's formula.

This module states that obligation once, as the field of a structure, and discharges
everything else:

* `CellModels.realize` — the graph-side obligation, unchanged and unproved;
* `false_of_isModel` — a model of an unsatisfiable CNF is a contradiction;
* `cellCNF_no_model` — no cell formula has a model, from `cellCNF_unsat`;
* `exclude_109_of_cellModels` — the `exclude_109` field of `MaxNineFamilyCertificates`,
  from `CellModels`.
* `CellCounts` — the same graph-side obligation restated as counting constraints on the
  cell's pair variables, with `of_cellCounts` proving that those constraints suffice to
  build `CellModels` (via `SevenLowAssign.caseBuildWith_eval`).  Everything formula-sided is
  discharged there, so the remaining work is purely combinatorial.

There is no certificate hypothesis anywhere in this module, and none downstream of it: the
certificates are consumed inside `cellCNF_unsat`, which is a kernel-checked theorem.
-/

namespace LeapsInBounds.Proofs.SevenLowBridge

open Std.Sat
open LeapsInBounds.Proofs.SevenLow.Cells
open LeapsInBounds.Proofs.SevenLow.CaseCNF
open LeapsInBounds.Proofs.SevenLow.Assign
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine

/-- A model of `cnf`: an assignment under which every clause is true.  `Std.Sat.CNF.Unsat` is
spelled `∀ a, CNF.eval a cnf = false` (`CNF.eval` takes the assignment first), so this is the
positive form of its negation — the direction a graph produces and the direction `Unsat`
rules out. -/
def IsModel (cnf : CNF Nat) (a : Nat → Bool) : Prop := CNF.eval a cnf = true

/-- A model of an unsatisfiable formula is a contradiction. -/
theorem false_of_isModel {cnf : CNF Nat} (h : cnf.Unsat) {a : Nat → Bool}
    (ha : IsModel cnf a) : False := by
  have h1 : CNF.eval a cnf = false := h a
  rw [IsModel, h1] at ha
  exact Bool.noConfusion ha

/-- **No cell formula has a model.** -/
theorem cellCNF_no_model (k : Nat) (hk : k < 19) (a : Nat → Bool) :
    IsModel (cellCNF k) a → False :=
  fun ha => false_of_isModel (cellCNF_unsat k hk) ha

/-- The graph-side obligation, as one field.

Given a red graph on twenty-five vertices avoiding a red `B₃` and a blue `B₁₀`
(`Avoiding 2 9`: the platform's book parameters are shifted by one, so `2` is the red page
cap and `9` the blue page cap), maximum red degree at most nine, and one hundred and nine red
edges, there is a normalised attachment cell `k < 19` and an assignment of `cellCNF k` that
satisfies it.  The assignment is the one the graph itself provides: the pair variables read
the red/blue colour of the one hundred and fifty-three unordered pairs among the eighteen
high vertices, and the counter variables read
the prefix sums the formula's sequential counters ask for.

Stating it as a structure rather than as a bare hypothesis keeps the obligation nameable and
replaceable: proving it closes `exclude_109`, and nothing else in this development depends on
how it is proved. -/
structure CellModels : Prop where
  /-- Every graph in the branch yields a cell and a model of that cell's formula. -/
  realize : ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → (∀ u, deg A u ≤ 9) →
    redEdgeCount A = 109 → ∃ (k : Nat) (a : Nat → Bool), k < 19 ∧ IsModel (cellCNF k) a

/-- **`exclude_109` from the graph-side obligation.**  This is the first field of
`MaxNineFamilyCertificates`, which `BookRamseyUpper25.exclude_maximum_degree_nine_of_families`
uses to close the maximum-degree-nine branch. -/
theorem exclude_109_of_cellModels (h : CellModels) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → (∀ u, deg A u ≤ 9) →
      redEdgeCount A = 109 → False := by
  intro A hA h9 hcount
  obtain ⟨k, a, hk, hmodel⟩ := h.realize A hA h9 hcount
  exact cellCNF_no_model k hk a hmodel

/-! ### The graph-side obligation, reduced to counting constraints

`SevenLowAssign.caseBuildWith_eval` proves that an assignment of the pair variables which
satisfies every `groupCons` constraint of a cell extends to a model of that cell's *whole*
formula, counter variables included.  Its only hypotheses are the length of the group list
and `Good` for each constraint: the variable bounds, the freshness of the auxiliary
variables, the counter's Sinz argument and the one-based to zero-based transcription are all
discharged inside `SevenLowAssign`.  So `CellModels.realize` is equivalent to the purely
combinatorial statement below. -/

/-- **The graph-side obligation, as counting constraints.**

For every graph in the 109-edge branch there is a normalised attachment cell `k < 19` and an
assignment `p` of that cell's pair variables such that every constraint the formula builder
attaches to each of the eighteen outside vertices is `Good p`.  The assignment is the graph's
own colouring of the `153` unordered pairs of the eighteen high vertices, transported to the
cell's numbering.  `Good` asks exactly for the two families of counts the graph knows:

* the red degree of each high vertex inside the high set equals `9 - |group(z)|`;
* for each low vertex `i`, the number of high red neighbours of `z` lying in `i`'s group
  equals (or, for `i = 6`, is at most) `3 - [z ~ i] - |N_L(i) ∩ group(z)|`.

No certificate hypothesis appears here: the nineteen archived LRAT proofs are consumed by
`cellCNF_unsat`, which is a kernel-checked theorem. -/
structure CellCounts : Prop where
  /-- Name the cell and supply the pair assignment satisfying its counting constraints. -/
  produce : ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → (∀ u, deg A u ≤ 9) →
    redEdgeCount A = 109 →
    ∃ (k : Nat) (p : Nat → Bool), k < 19 ∧
      ∀ z ∈ List.range (cellGroups k).length,
        ∀ c ∈ groupCons (cellMasks k) (cellGroups k) z, Good p c

/-- Each of the nineteen cells has exactly eighteen outside vertices. -/
theorem cellGroups_length (k : Nat) (hk : k < 19) : (cellGroups k).length = 18 := by
  interval_cases k <;> decide

/-- **Counting constraints give the model `realize` asks for.**  The model is read off the
formula builder with `p` as its pair assignment; `caseBuildWith_eval` proves every clause of
`caseCNFList (cellMasks k) (cellGroups k)` true under it, and that clause list is exactly
`cellCNF k`. -/
theorem of_cellCounts (h : CellCounts) : CellModels where
  realize := by
    intro A hA h9 hcount
    obtain ⟨k, p, hk, hgood⟩ := h.produce A hA h9 hcount
    let a : Nat → Bool := fun w =>
      (caseBuildWith (cellMasks k) (cellGroups k) p).2.2 (w + 1)
    refine ⟨k, a, hk, ?_⟩
    have hmodel := caseBuildWith_eval (cellMasks k) (cellGroups k) p
      (cellGroups_length k hk) hgood
    simpa [IsModel, a, cellCNF, cellCNFList] using hmodel

/-- **`exclude_109` from counting constraints.**  Composing this with a proof of
`CellCounts` closes the 109-edge branch with no external obligation left. -/
theorem exclude_109_of_cellCounts (h : CellCounts) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → (∀ u, deg A u ≤ 9) →
      redEdgeCount A = 109 → False :=
  exclude_109_of_cellModels (of_cellCounts h)

end LeapsInBounds.Proofs.SevenLowBridge
