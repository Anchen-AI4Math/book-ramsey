module
public import LeapsInBounds.Proofs.Book310.NineDesigns
public import LeapsInBounds.Proofs.BookRamseyDefectContactClose
@[expose] public section


namespace BookRamsey.EightDesigns
open LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.BookRamsey (UpperBound)

def remaining : List QModel :=
  Five.fiveLeft.map Five.Design.model ++ threeRemaining.map ThreeCase.model

theorem count : remaining.length = 8 := by decide +kernel

def Closed : Prop := ∀ q ∈ remaining, TenDesigns.Excluded q

theorem reduce : NineDesigns.Closed ↔ Closed := by
  constructor
  · intro h q hq
    apply h q
    simp only [remaining,NineDesigns.remaining,Five.six,Five.fiveLeft,
      List.mem_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil] at hq ⊢
    tauto
  · intro h q hq
    have sub : q ∈ remaining ∨ q = Five.designs[31].model := by
      simp only [remaining,NineDesigns.remaining,Five.six,Five.fiveLeft,
        List.mem_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil] at hq ⊢
      tauto
    rcases sub with hn | rfl
    · exact h q hn
    · intro A a b
      exact Five.Forced.exclude a b

theorem upper_iff : UpperBound 3 10 25 ↔ Closed := NineDesigns.upper_iff.trans reduce

theorem exact_iff : Ramsey 3 10 = 25 ↔ Closed := NineDesigns.exact_iff.trans reduce

#print axioms upper_iff
#print axioms exact_iff
end BookRamsey.EightDesigns
