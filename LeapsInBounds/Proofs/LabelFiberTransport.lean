module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Transporting labels along equal-fibre bijections

The 109-edge branch has to name the eighteen high vertices of a graph by the numbers
`0,…,17` of a normalised attachment cell.  The cell prescribes, for each number, the set of
low vertices that high vertex is joined to; the graph supplies a multiset of attachment sets
with the same multiplicities.  What is needed is a bijection from the cell's numbers onto the
graph's high vertices that preserves the attachment set.

That is a statement about two finite label functions with the same fibre cardinalities, and
it is useful in every edge-count branch.  It is stated and proved once here, with no graph,
no certificate and no search:

* `exists_equiv_of_fiber_counts` — equal fibre cardinalities give a label-preserving
  equivalence between the domains;
* `exists_equiv_of_finset_fiber_counts` — the same statement for two explicit finsets,
  returning an equivalence between their subtypes.

Both are constructive: the equivalence is the composite of `Equiv.sigmaFiberEquiv`, a
fibrewise `Fintype.equivOfCardEq`, and `Equiv.sigmaFiberEquiv` again.  `Classical.choice`
selects the fibrewise equivalences; the label-preservation is read off the sigma index.
-/

namespace LeapsInBounds.Proofs.LabelFiberTransport

/-- **Equal fibre cardinalities give a label-preserving equivalence.**

If `f : α → ι` and `g : β → ι` have the same number of elements over every label `t : ι`,
then there is an equivalence `e : α ≃ β` with `g (e x) = f x` for every `x`. -/
theorem exists_equiv_of_fiber_counts
    {α β ι : Type*} [Fintype α] [Fintype β] [DecidableEq ι]
    (f : α → ι) (g : β → ι)
    (h : ∀ t : ι, (Finset.univ.filter (fun x => f x = t)).card =
                  (Finset.univ.filter (fun y => g y = t)).card) :
    ∃ e : α ≃ β, ∀ x, g (e x) = f x := by
  classical
  have hcard (t : ι) :
      Fintype.card {x : α // f x = t} = Fintype.card {y : β // g y = t} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h t
  let F : (t : ι) → {x : α // f x = t} ≃ {y : β // g y = t} :=
    fun t => Fintype.equivOfCardEq (hcard t)
  let e : α ≃ β :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight F).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨e, ?_⟩
  intro x
  have hx : e x = ((F (f x)) ⟨x, rfl⟩ : {y : β // g y = f x}).1 := by
    rfl
  rw [hx]
  exact ((F (f x)) ⟨x, rfl⟩).property

/-- The fibre counts of a label function on a finset, as `Fintype.card` of the subtype
over the finset's elements. -/
private theorem finset_fiber_card {α : Type*} [DecidableEq α] (s : Finset α)
    {ι : Type*} [DecidableEq ι] (f : α → ι) (t : ι) :
    Fintype.card {x : {x // x ∈ s} // f x.1 = t} =
      (s.filter (fun x => f x = t)).card := by
  classical
  let e : {x : {x // x ∈ s} // f x.1 = t} ≃ (s.filter (fun x => f x = t)) :=
    { toFun := fun x => ⟨x.1.1, by simp [x.2]⟩
      invFun := fun y => ⟨⟨y.1, by
        have hy := y.2
        simp only [Finset.mem_filter] at hy
        exact hy.1⟩, by
        have hy := y.2
        simp only [Finset.mem_filter] at hy
        exact hy.2⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun y => by ext; rfl }
  simpa using (Fintype.card_congr e)

/-- **Equal fibre cardinalities on two finsets give a label-preserving equivalence
between their subtypes.**  This is the form the graph normalisation uses: `s` is the
cell's list of outside positions, `t` the graph's high-vertex set. -/
theorem exists_equiv_of_finset_fiber_counts
    {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (s : Finset α) (t : Finset β) (f : α → ι) (g : β → ι)
    (h : ∀ l : ι, (s.filter (fun x => f x = l)).card =
                  (t.filter (fun y => g y = l)).card) :
    ∃ e : {x // x ∈ s} ≃ {y // y ∈ t},
      ∀ x, g ((e x).1) = f x.1 := by
  classical
  apply exists_equiv_of_fiber_counts
    (f := fun x : {x // x ∈ s} => f x.1)
    (g := fun y : {y // y ∈ t} => g y.1)
  intro l
  rw [← Fintype.card_subtype (p := fun x : {x // x ∈ s} => f x.1 = l)]
  rw [← Fintype.card_subtype (p := fun y : {y // y ∈ t} => g y.1 = l)]
  rw [finset_fiber_card, finset_fiber_card]
  exact h l

end LeapsInBounds.Proofs.LabelFiberTransport
