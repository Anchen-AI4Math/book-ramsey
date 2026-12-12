module
public import LeapsInBounds.Proofs.BookRamseyDefectContactNormal
public import LeapsInBounds.Proofs.BookRamseyDefectContactTransport
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Forced
set_option maxHeartbeats 50000000
set_option maxRecDepth 16384



variable {A : Fin 25 → Fin 25 → ℤ}

theorem exclude (a : Fin p.m ≃ {u // u ∈ lowVertices A})
    (b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot p A a b := by
  intro h
  obtain ⟨b',s,hs,h',ht,hb⟩ := transport h
  exact no_normal s hs h' ht hb

end Five.Forced
namespace Five

variable {A : Fin 25 → Fin 25 → ℤ}

def fiveLeft : List Design :=
  [designs[0], designs[26], designs[27], designs[29], designs[36]]

theorem cover_110_five (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 110) : ∃ c ∈ fiveLeft, Occurs A c := by
  obtain ⟨c,hc,occ⟩ := cover_110_six h d edges
  have sub : c = designs[31] ∨ c ∈ fiveLeft := by
    simp only [six,fiveLeft,List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    tauto
  rcases sub with rfl|hn
  · obtain ⟨a,b,hr,_⟩ := occ
    exact (Forced.exclude a b hr).elim
  · exact ⟨c,hn,occ⟩

#print axioms Forced.exclude
#print axioms cover_110_five
end Five
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
