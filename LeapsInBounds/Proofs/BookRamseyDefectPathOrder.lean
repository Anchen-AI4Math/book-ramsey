module
public import LeapsInBounds.Proofs.BookRamseyDefectPathSideNormal
public import LeapsInBounds.Proofs.BookRamseyDefectPathExclude10

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

/-- If reflection preserves the marked pair and pivot row, the two
normalized side codes can be placed in nondecreasing index order. -/
theorem ordered {t : Choice} (hr : Reduced a b t) (ht : t ∈ twelve)
    (S : List (List ℕ)) (hl : sideGraphs t l = S) (hright : sideGraphs t r = S)
    (hval : ∀ x, val t.1 (flip x) = val t.1 x)
    (hmark : ∀ x, (flip x = t.2.1 ∨ flip x = t.2.2) ↔ (x = t.2.1 ∨ x = t.2.2)) :
    ∃ a' b' i j, ∃ (hi : i < S.length) (hj : j < S.length), i ≤ j ∧
      Reduced (A := A) a' b' t ∧ Matches (localRow b' l) S[i] ∧ Matches (localRow b' r) S[j] := by
  obtain ⟨b',x,y,h',hx,hy,ex,ey⟩ := normal_sides ht hr
  rw [hl] at hx
  rw [hright] at hy
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  by_cases hij : i ≤ j
  · exact ⟨a,b',i,j,hi,hj,hij,h',ex,ey⟩
  have hp : (∀ k, flip (pos l k) = pos r k) ∧ (∀ k, flip (pos r k) = pos l k) :=
    by decide +kernel
  refine ⟨revLow.trans a,flip.trans b',j,i,hj,hi,by omega,⟨reflected h'.1,?_,?_⟩,?_,?_⟩
  · funext x
    change row b' (flip v) (flip x) = _
    rw [compatible.2.2.2,h'.2.1,hval]
  · intro x
    change deficit 2 9 A (a (revLow c)).1 (b' (flip x)).1 = _
    rw [compatible.2.2.1]
    change μ a b' (flip x) = _
    simp only [h'.2.2, hmark]
  · intro u w
    change row b' (flip (pos l u)) (flip (pos l w)) = _
    rw [hp.1,hp.1]
    exact ey u w
  · intro u w
    change row b' (flip (pos r u)) (flip (pos r w)) = _
    rw [hp.2,hp.2]
    exact ex u w

#print axioms ordered
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
