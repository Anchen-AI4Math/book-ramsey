module
public import LeapsInBounds.Proofs.OneLow112.AllIndexed
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
coverInterval firstTen 0 10 []
coverInterval middleOne 452 1 []

theorem all_indexed : ∀ d ∈ surv828, Indexed d := by
  have left : ∀ d ∈ (surv828.drop 0).take 452, Indexed d :=
    append_indexed (i := 0) (a := 10) (b := 442) firstTen lower_indexed
  have front : ∀ d ∈ surv828.take 453, Indexed d :=
    append_indexed (i := 0) (a := 452) (b := 1) left middleOne
  intro d h
  rw [← List.take_append_drop 453 surv828, List.mem_append] at h
  exact h.elim (front d) (upper_indexed d)

#print axioms all_indexed
end LeapsInBounds.Proofs.OneLow112.Packed
