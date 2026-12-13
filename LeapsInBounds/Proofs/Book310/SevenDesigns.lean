module
public import LeapsInBounds.Proofs.Book310.EightDesigns
public import LeapsInBounds.Proofs.BookRamseyDefectShapeClose
@[expose] public section


namespace BookRamsey.SevenDesigns
open LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.BookRamsey (UpperBound)

def remaining : List QModel :=
  Five.fiveLeft.map Five.Design.model ++ twoRemaining.map ThreeCase.model

theorem count : remaining.length = 7 := by decide +kernel

def Closed : Prop := ∀ q ∈ remaining, TenDesigns.Excluded q

theorem reduce : EightDesigns.Closed ↔ Closed := by
  constructor
  · intro h q hq
    apply h q
    simp only [remaining,EightDesigns.remaining,threeRemaining,twoRemaining,
      List.mem_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil] at hq ⊢
    tauto
  · intro h q hq
    have sub : q ∈ remaining ∨ q = threeCases[6].model := by
      simp only [remaining,EightDesigns.remaining,threeRemaining,twoRemaining,
        List.mem_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil] at hq ⊢
      tauto
    rcases sub with hn | rfl
    · exact h q hn
    · intro A a b
      exact TripleAnchor.exclude a b

theorem upper_iff : UpperBound 3 10 25 ↔ Closed := EightDesigns.upper_iff.trans reduce

theorem exact_iff : Ramsey 3 10 = 25 ↔ Closed := EightDesigns.exact_iff.trans reduce

#print axioms upper_iff
#print axioms exact_iff
end BookRamsey.SevenDesigns
