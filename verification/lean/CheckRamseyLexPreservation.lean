import RamseyLexPreservation

open RamseyCNF

#print axioms RamseyCNF.bad_of_notLex
#print axioms RamseyCNF.notLex_of_bad
#print axioms RamseyCNF.lexGood_of_compressed
#print axioms RamseyCNF.simultaneous_lex

example (a : Nat → Bool) (h : lexGood a [(1,1),(2,4),(3,3),(4,2)]) : lexGood a [(2,4)] := by
  apply lexGood_of_compressed a _ _ _ _ _ _ h
  · unfold InEdgeOrder
    decide
  · unfold InEdgeOrder
    decide
  · intro p hp
    have equal : p = (2,4) := by simpa using hp
    simp [equal]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨(2,4), by simp, by decide, Or.inl rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(2,4), by simp, by decide, Or.inr rfl⟩
