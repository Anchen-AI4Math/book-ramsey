import RamseySharedCNF

namespace RamseyCNF

open Std.Sat

abbrev NumberedBlock := ModelBlock Nat × List (CNF.Clause Nat)

def matchesBlock (decode : Nat → SharedAtom Nat) (record : NumberedBlock) : Bool :=
  decide (record.2.map (CNF.Clause.relabel decode) = record.1.clauses)

theorem matchesBlock_clause (decode : Nat → SharedAtom Nat) (record : NumberedBlock)
    (matched : matchesBlock decode record = true) (c : CNF.Clause Nat) (hc : c ∈ record.2) :
    CNF.Clause.relabel decode c ∈ record.1.clauses := by
  have eq : record.2.map (CNF.Clause.relabel decode) = record.1.clauses :=
    of_decide_eq_true matched
  rw [← eq]
  exact List.mem_map.mpr ⟨c, hc, rfl⟩

/-- All records must use the same numeric decoder. The graph hypothesis is
supplied separately for each block; the parsed clause stream supplies the tape. -/
theorem matchedTape_model (a : Nat → Bool) (decode : Nat → SharedAtom Nat)
    (records : List NumberedBlock)
    (matched : ∀ record ∈ records, matchesBlock decode record = true)
    (conditions : ∀ record ∈ records, record.1.condition a) :
    ∃ model, ∀ c ∈ (records.flatMap Prod.snd).toArray, CNF.Clause.eval model c = true := by
  refine ⟨sharedAssignment a ∘ decode, ?_⟩
  intro c hc
  have hc' : c ∈ records.flatMap Prod.snd := by simpa using hc
  obtain ⟨record, hr, hclause⟩ := List.mem_flatMap.mp hc'
  have sat := (cnfList_sat_iff _ _).1 (record.1.sat a (conditions record hr)) _
    (matchesBlock_clause decode record (matched record hr) c hclause)
  simpa only [clauseSat, CNF.Clause.eval_relabel] using sat

def ModelBlock.atLeastTwo (guards xs : List (Literal Nat)) : ModelBlock Nat where
  clauses := atLeastTwoClauses (liftInputsShared guards) (liftInputsShared xs)
  condition a := (∀ lit ∈ guards, literalTrue a lit = false) → 2 ≤ trueCount a xs
  sat a h := by
    apply guardedAtLeastTwo_sat
    intro allFalse
    rw [trueCount_lift]
    apply h
    intro lit hlit
    exact allFalse (liftLiteral lit) (List.mem_map.mpr ⟨lit, hlit, rfl⟩)

end RamseyCNF
