module
public import LeapsInBounds.Proofs.OneLow112.Global
public import LeapsInBounds.Proofs.OneLow112.RemainingEleven
public import LeapsInBounds.Proofs.OneLow112.AllIndexed

@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine

theorem exclude_112 (A : Fin 25 → Fin 25 → ℤ)
    (h : Avoiding 2 9 A) (cap : ∀ u, deg A u ≤ 9) (e : redEdgeCount A = 112) : False := by
  obtain ⟨d,hd,bad⟩ := remaining_after_eleven h cap e
  exact bad (global_checked (hd.elim (lower_indexed d) (upper_indexed d)))

#print axioms exclude_112
end LeapsInBounds.Proofs.OneLow112.Packed
