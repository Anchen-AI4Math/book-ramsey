module
public import LeapsInBounds.Proofs.Book310.TenDesigns
public import LeapsInBounds.Proofs.BookRamseyDefectDoubleClose
@[expose] public section


namespace BookRamsey.NineDesigns
open LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.BookRamsey (UpperBound)

def remaining : List QModel :=
  Five.six.map Five.Design.model ++ threeRemaining.map ThreeCase.model

theorem count : remaining.length = 9 := by decide +kernel

def Closed : Prop := ∀ q ∈ remaining, TenDesigns.Excluded q

theorem reduce : TenDesigns.Closed ↔ Closed := by
  constructor
  · intro h q hq
    apply h q
    simp only [remaining,TenDesigns.remaining,threeRemaining,fourCases,
      List.mem_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil] at hq ⊢
    tauto
  · intro h q hq
    have sub : q ∈ remaining ∨ q = threeCases[4].model := by
      simp only [remaining,TenDesigns.remaining,threeRemaining,fourCases,
        List.mem_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil] at hq ⊢
      tauto
    rcases sub with hn | rfl
    · exact h q hn
    · intro A a b
      exact Doubles.exclude a b

theorem upper_iff : UpperBound 3 10 25 ↔ Closed := TenDesigns.upper_iff.trans reduce

theorem exact_iff : Ramsey 3 10 = 25 ↔ Closed := TenDesigns.exact_iff.trans reduce

#print axioms upper_iff
#print axioms exact_iff
end BookRamsey.NineDesigns
