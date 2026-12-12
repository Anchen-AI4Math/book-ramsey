module

public import LeapsInBounds.Proofs.BookRamseyPageCaps
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-!
# Isomorphism-invariant inputs for the order-25 classification

The finite classifier uses a labelled representative with one distinguished
root at vertex zero. This file proves that every platform graph and every
degree-list condition can be transported to that representative without
changing either forbidden-book condition.
-/

namespace LeapsInBounds.Proofs.BookRamsey310Classification

open LeapsInBounds.BookRamsey

noncomputable section

local instance graphNeighborFintype {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : Fintype (G.neighborSet v) := Fintype.ofFinite _

/-- Pull back a platform graph along a vertex permutation. -/
def relabelGraph {V : Type*} (G : SimpleGraph V) (e : V ≃ V) : SimpleGraph V := G.comap e

@[simp] theorem relabelGraph_adj {V : Type*} (G : SimpleGraph V) (e : V ≃ V)
    (u v : V) : (relabelGraph G e).Adj u v ↔ G.Adj (e u) (e v) := Iff.rfl

/-- The relabelled graph is isomorphic to its source via the relabelling map. -/
def relabelGraphIso {V : Type*} (G : SimpleGraph V) (e : V ≃ V) :
    relabelGraph G e ≃g G where
  toEquiv := e
  map_rel_iff' := by simp [relabelGraph]

/-- A forbidden book is unchanged by a vertex relabelling. -/
theorem hasBook_relabel_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : V ≃ V) (m : ℕ) :
    HasBook (relabelGraph G e) m ↔ HasBook G m := by
  constructor
  · intro h
    exact h.map e.toEmbedding (by intro a b hab; exact hab)
  · intro h
    exact h.map e.symm.toEmbedding (by intro a b hab; simpa [relabelGraph] using hab)

@[simp] theorem relabelGraph_compl {V : Type*} (G : SimpleGraph V) (e : V ≃ V) :
    relabelGraph (Gᶜ) e = (relabelGraph G e)ᶜ := by
  ext a b
  simp [relabelGraph, SimpleGraph.compl_adj]

/-- The platform avoidance condition for the exact target books. -/
def Avoids310 {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ HasBook G 3 ∧ ¬ HasBook Gᶜ 10

/-- Both platform book exclusions are invariant under relabelling. -/
theorem avoids310_relabel_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : V ≃ V) :
    Avoids310 (relabelGraph G e) ↔ Avoids310 G := by
  constructor
  · rintro ⟨hr, hb⟩
    constructor
    · intro hG
      exact hr ((hasBook_relabel_iff G e 3).mpr hG)
    · intro hG
      have hrel : HasBook (relabelGraph (Gᶜ) e) 10 :=
        (hasBook_relabel_iff (Gᶜ) e 10).mpr hG
      exact hb (by simpa using hrel)
  · rintro ⟨hr, hb⟩
    constructor
    · intro hG
      exact hr ((hasBook_relabel_iff G e 3).mp hG)
    · intro hG
      have hrel : HasBook (relabelGraph (Gᶜ) e) 10 := by
        rw [relabelGraph_compl]
        exact hG
      exact hb ((hasBook_relabel_iff (Gᶜ) e 10).mp hrel)

/-- The set of allowed degrees used by a finite classification window. -/
def DegreeTypes {V : Type*} [Fintype V] (G : SimpleGraph V) (vals : List ℕ) : Prop :=
  ∀ v, G.degree v ∈ vals

theorem degree_relabel {V : Type*} [Fintype V] (G : SimpleGraph V)
    (e : V ≃ V) (v : V) :
    (relabelGraph G e).degree v = G.degree (e v) := by
  classical
  exact (relabelGraphIso G e).degree_eq v |>.symm

/-- Every degree-list premise is preserved in both directions by relabelling. -/
theorem degreeTypes_relabel_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (e : V ≃ V) (vals : List ℕ) :
    DegreeTypes (relabelGraph G e) vals ↔ DegreeTypes G vals := by
  constructor
  · intro h v
    obtain ⟨u, rfl⟩ := e.surjective v
    simpa [DegreeTypes, degree_relabel] using h u
  · intro h v
    simpa [DegreeTypes, degree_relabel] using h (e v)

/-- The permutation that moves a chosen root to the platform's distinguished
vertex `0`. -/
def rootToZero (root : Fin 25) : Fin 25 ≃ Fin 25 := Equiv.swap 0 root

@[simp] theorem rootToZero_zero (root : Fin 25) : rootToZero root 0 = root := by
  simp [rootToZero]

theorem rootToZero_adj {G : SimpleGraph (Fin 25)} (root v : Fin 25) :
    (relabelGraph G (rootToZero root)).Adj 0 v ↔
      G.Adj root (rootToZero root v) := by
  simp [rootToZero_zero]

/-- Classification completeness for root-normalized inputs: every graph with
the platform avoidance property and any degree-list premise has an isomorphic
representative whose selected root is vertex zero. The root degree, forbidden
books, and degree-list premise are all preserved. -/
theorem root_normalization_complete
    (G : SimpleGraph (Fin 25)) (root : Fin 25) (vals : List ℕ)
    (havoid : Avoids310 G) (hdegrees : DegreeTypes G vals) :
    ∃ H : SimpleGraph (Fin 25), ∃ e : Fin 25 ≃ Fin 25,
      H = relabelGraph G e ∧ e 0 = root ∧ Avoids310 H ∧
      DegreeTypes H vals ∧ H.degree 0 = G.degree root := by
  let e := rootToZero root
  refine ⟨relabelGraph G e, e, rfl, rootToZero_zero root, ?_, ?_, ?_⟩
  · exact (avoids310_relabel_iff G e).2 havoid
  · exact (degreeTypes_relabel_iff G e vals).2 hdegrees
  · rw [degree_relabel, rootToZero_zero]

end

end LeapsInBounds.Proofs.BookRamsey310Classification
