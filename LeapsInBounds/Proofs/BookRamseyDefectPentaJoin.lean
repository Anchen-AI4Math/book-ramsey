module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaActual
public import LeapsInBounds.Proofs.BookRamseyDefectPentaObstruction
public import LeapsInBounds.Proofs.BookRamseyDefectFiveRemaining
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
variable {A : Fin 25 → Fin 25 → ℤ}

theorem Penta.exclude (α : Fin Penta.q.m ≃ {u // u ∈ lowVertices A})
    (β : Fin Penta.q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot Penta.q A α β :=
  fun h => Penta.impossible (Penta.actual h)

namespace Five
def twelve : List Design :=
  [designs[0], designs[11], designs[12], designs[15], designs[16], designs[18],
   designs[26], designs[27], designs[29], designs[31], designs[33], designs[36]]

set_option maxHeartbeats 3000000 in
theorem cover_110_twelve (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 110) : ∃ c ∈ twelve, Occurs A c := by
  obtain ⟨c,hc,a,b,hr,hs⟩ := cover_110_remaining h d edges
  refine ⟨c,?_,a,b,hr,hs⟩
  have ne : c ≠ designs[21] := by
    intro he
    subst c
    exact Penta.exclude a b hr
  simp only [remaining,twelve,List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
  rcases hc with m|m|m|m|m|m|m|m|m|m|m|m|m
  all_goals first | exact (ne m).elim | simp only [m, true_or, or_true]

#print axioms Penta.exclude
#print axioms cover_110_twelve
end Five
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
