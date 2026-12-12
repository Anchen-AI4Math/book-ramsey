module
public import LeapsInBounds.Proofs.BookRamseyDefectShapeCert
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


theorem Model.closed {k : Kind} {t : Block} (h : Model k t) : False := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := (show ∀ i : Kind, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide +kernel) k
  rcases hk with rfl|rfl|rfl|rfl
  · exact Shape0.close h
  · exact Shape1.close h
  · exact Shape2.close h
  · exact Shape3.close h

theorem exclude {A : Fin 25 → Fin 25 → ℤ}
    (a : Fin p.m ≃ {u // u ∈ lowVertices A})
    (b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot p A a b := by
  intro hr
  have h := actual hr
  obtain ⟨k,⟨s⟩⟩ := h.layout
  exact (s.feasible h).closed

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
variable {A : Fin 25 → Fin 25 → ℤ}

def twoRemaining : List ThreeCase :=
  [threeCases[0],threeCases[5]]

theorem cover_111_two (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 111) :
    ∃ c ∈ twoRemaining, ∃ (a : Fin c.model.m ≃ {u // u ∈ lowVertices A})
      (b : Fin c.model.n ≃ {u // u ∈ Finset.univ \ lowVertices A}),
      RealizedQuot c.model A a b ∧ (rootLabels c.model).Pairwise (· < ·) := by
  obtain ⟨c,hc,a,b,hr,hs⟩ := cover_111_three h d edges
  refine ⟨c,?_,a,b,hr,hs⟩
  have hne : c ≠ threeCases[6] := by
    intro he
    subst c
    exact TripleAnchor.exclude a b hr
  simp only [threeRemaining, twoRemaining, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  tauto

end LeapsInBounds.Proofs.BookRamseyDefectQuotient

