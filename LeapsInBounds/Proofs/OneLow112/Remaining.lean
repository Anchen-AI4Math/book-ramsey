module
public import LeapsInBounds.Proofs.OneLow112.Region000_005
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- All certified intervals and the separator are removed on the original graph side. -/
theorem remaining_after_six {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (cap : ∀ u, deg A u ≤ 9) (h112 : redEdgeCount A = 112) :
    ∃ d, (d ∈ (surv828.drop 5).take 447 ∨ d ∈ surv828.drop 453) ∧ ¬Certified d := by
  obtain ⟨d,hd,ne,bad⟩ := remaining_112 h cap h112
  refine ⟨d,?_,bad⟩
  have first : d ∉ surv828.take 5 := fun m => bad (intervalRegion000_005 d m)
  rw [← List.take_append_drop 5 surv828,List.mem_append] at hd
  have tail := hd.resolve_left first
  rw [← List.take_append_drop 447 (surv828.drop 5),List.mem_append,List.drop_drop] at tail
  rcases tail with m|m
  · exact Or.inl m
  · have e : surv828.drop (5+447) = survSep00 :: surv828.drop 453 := by
      rfl
    rw [e,List.mem_cons] at m
    exact Or.inr (m.resolve_left ne)

#print axioms remaining_after_six
end LeapsInBounds.Proofs.OneLow112.Packed
