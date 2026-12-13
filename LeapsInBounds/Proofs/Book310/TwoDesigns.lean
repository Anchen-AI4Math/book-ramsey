module
public import LeapsInBounds.Proofs.Book310.SevenDesigns
public import LeapsInBounds.Proofs.BookRamseyDefectFinish110
@[expose] public section


namespace BookRamsey.TwoDesigns
open LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.BookRamsey (UpperBound)

def remaining : List QModel := twoRemaining.map ThreeCase.model

theorem count : remaining.length = 2 := by decide +kernel

def Closed : Prop := ∀ q ∈ remaining, TenDesigns.Excluded q

theorem reduce : SevenDesigns.Closed ↔ Closed := by
  constructor
  · intro h q hq
    exact h q (List.mem_append_right _ hq)
  · intro h q hq
    rcases List.mem_append.mp hq with hx|hx
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      simp only [Five.fiveLeft,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact fun _ => Five.Dual.Grid.G00.exclude
      · exact fun _ => Five.Dual.Grid.G20.exclude
      · exact fun _ => Five.Dual.Grid.G21.exclude
      · exact fun _ => Five.Dual.Grid.G23.exclude
      · exact fun _ => Five.Dual.Trio.exclude
    · exact h q hx

theorem upper_iff : UpperBound 3 10 25 ↔ Closed := SevenDesigns.upper_iff.trans reduce

theorem exact_iff : Ramsey 3 10 = 25 ↔ Closed := SevenDesigns.exact_iff.trans reduce

#print axioms upper_iff
#print axioms exact_iff
end BookRamsey.TwoDesigns
