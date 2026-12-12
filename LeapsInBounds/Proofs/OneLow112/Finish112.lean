module
public import LeapsInBounds.Proofs.OneLow112.Global
public import LeapsInBounds.Proofs.OneLow112.GraphCore
public import LeapsInBounds.Proofs.OneLow112.EveryRow

@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine

theorem exclude_112 (A : Fin 25 → Fin 25 → ℤ)
    (h : Avoiding 2 9 A) (cap : ∀ u, deg A u ≤ 9) (e : redEdgeCount A = 112) : False := by
  obtain ⟨r,S,T,ψ,root,ht,hu,_,dt,cyc,valid,least⟩ := LeapsInBounds.Proofs.BookRamseyOneLow112.canonical_deficit_112 h cap e
  exact reject h root ht hu dt cyc (global_checked (all_indexed _ (Prefix.stageA_ok _ valid least)))

#print axioms exclude_112
end LeapsInBounds.Proofs.OneLow112.Packed
