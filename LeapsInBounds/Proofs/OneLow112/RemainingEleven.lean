module
public import LeapsInBounds.Proofs.OneLow112.Remaining
public import LeapsInBounds.Proofs.OneLow112.Selected
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem certified005_010 : ∀ d ∈ (surv828.drop 5).take 5, Certified d :=
  resolved005_010

theorem remaining_after_eleven {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (cap : ∀ u, deg A u ≤ 9) (h112 : redEdgeCount A = 112) :
    ∃ d, (d ∈ (surv828.drop 10).take 442 ∨ d ∈ surv828.drop 453) ∧ ¬Certified d := by
  obtain ⟨d,hd,bad⟩ := remaining_after_six h cap h112
  refine ⟨d,?_,bad⟩
  rcases hd with m|m
  · rw [show 447 = 5 + 442 from rfl, List.take_add,List.drop_drop,List.mem_append] at m
    exact Or.inl (m.resolve_left (fun h => bad (certified005_010 d h)))
  · exact Or.inr m

#print axioms certified005_010
#print axioms remaining_after_eleven
end LeapsInBounds.Proofs.OneLow112.Packed
