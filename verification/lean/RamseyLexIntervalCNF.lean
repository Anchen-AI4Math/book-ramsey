module

public import RamseyStructuralCNF

@[expose] public section

namespace RamseyCNF

open Std.Sat

variable {α : Type}

/-- On equal prefixes a greater red/blue word has a red edge where the
compared word first has a blue edge. Equal words are permitted. -/
def lexGood (a : α → Bool) : List (α × α) → Prop
  | [] => True
  | (l,r)::rest => (a l = true ∧ a r = false) ∨ (a l = a r ∧ lexGood a rest)

def lexGuard : Option α → List (Literal α)
  | none => []
  | some v => [(v,false)]

def lexActive (a : α → Bool) (gate : Option α) : Bool :=
  (gate.map a).getD true

/-- Exact ordering in `exact/general.py:lex_ge`. At each position the
comparison precedes the two implications that propagate an equal prefix. -/
def lexClauses (prefixBit : Nat → α) (gate : Option α) :
    List (α × α) → List (CNF.Clause α)
  | [] => []
  | [(l,r)] => [lexGuard gate ++ [(l,true),(r,false)]]
  | (l,r)::(u,v)::rest =>
    let old := lexGuard gate
    let next := prefixBit 0
    [old ++ [(l,true),(r,false)],
     old ++ [(l,false),(r,false),(next,true)],
     old ++ [(l,true),(r,true),(next,true)]] ++
    lexClauses (fun i => prefixBit (i+1)) (some next) ((u,v)::rest)

theorem lexGuard_sat_iff (a : α → Bool) (gate : Option α) (body : CNF.Clause α) :
    clauseSat a (lexGuard gate ++ body) ↔ lexActive a gate = false ∨ clauseSat a body := by
  cases gate with
  | none => simp [lexGuard, lexActive]
  | some v =>
    cases hv : a v <;> simp [lexGuard, lexActive, clauseSat, hv]

private theorem lexComparison_sat (a : α → Bool) (gate : Option α) (l r : α)
    (rest : List (α × α)) (hg : lexActive a gate = true → lexGood a ((l,r)::rest)) :
    clauseSat a (lexGuard gate ++ [(l,true),(r,false)]) := by
  rw [lexGuard_sat_iff]
  cases hgate : lexActive a gate
  · exact Or.inl rfl
  · right
    rcases hg hgate with hgt | heq
    · simp [clauseSat, hgt.1, hgt.2]
    · cases hl : a l <;> simp [clauseSat, hl, ← heq.1]

private theorem lexCarries_sat (a : α → Bool) (gate : Option α) (l r next : α)
    (hn : a next = (lexActive a gate && (a l == a r))) :
    clauseSat a (lexGuard gate ++ [(l,false),(r,false),(next,true)]) ∧
    clauseSat a (lexGuard gate ++ [(l,true),(r,true),(next,true)]) := by
  simp only [lexGuard_sat_iff]
  cases hgate : lexActive a gate <;> cases hl : a l <;> cases hr : a r <;>
    simp [clauseSat, hn, hgate, hl, hr]

/-- Set every prefix flag to true exactly when the original gate is active
and the comparisons so far are equal. These flags satisfy the full block. -/
theorem lexClauses_sat (a : α → Bool) (prefixBit : Nat → α) (gate : Option α)
    (pairs : List (α × α))
    (hg : lexActive a gate = true → lexGood a pairs)
    (hb : ∀ i, a (prefixBit i) =
      (lexActive a gate && (pairs.take (i+1)).all (fun p => a p.1 == a p.2))) :
    CNF.Sat a ⟨(lexClauses prefixBit gate pairs).toArray⟩ := by
  induction pairs generalizing prefixBit gate with
  | nil => simp [lexClauses, cnfList_sat_iff]
  | cons head tail ih =>
    obtain ⟨l,r⟩ := head
    have first := lexComparison_sat a gate l r tail hg
    cases tail with
    | nil =>
      rw [cnfList_sat_iff]
      simpa [lexClauses] using first
    | cons next rest =>
      obtain ⟨u,v⟩ := next
      have hn : a (prefixBit 0) = (lexActive a gate && (a l == a r)) := by simpa using hb 0
      obtain ⟨carryR,carryB⟩ := lexCarries_sat a gate l r (prefixBit 0) hn
      have ht : lexActive a (some (prefixBit 0)) = true → lexGood a ((u,v)::rest) := by
        intro on
        have hh : (lexActive a gate && (a l == a r)) = true := by simpa [lexActive, hn] using on
        have ha : lexActive a gate = true := (Bool.and_eq_true_iff.mp hh).1
        have same : a l = a r := by simpa using (Bool.and_eq_true_iff.mp hh).2
        rcases hg ha with higher | eqTail
        · simp [higher.1, higher.2] at same
        · exact eqTail.2
      have hp (i : Nat) : a (prefixBit (i+1)) =
          (lexActive a (some (prefixBit 0)) &&
             (((u,v)::rest).take (i+1)).all (fun p => a p.1 == a p.2)) := by
        simpa [lexActive, hn, Bool.and_assoc] using hb (i+1)
      have restSat := ih (fun i => prefixBit (i+1)) (some (prefixBit 0)) ht hp
      apply (cnfList_sat_iff a _).2
      intro c hc
      simp only [lexClauses, List.mem_append] at hc
      rcases hc with top | bottom
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at top
        rcases top with rfl | rfl | rfl
        · exact first
        · exact carryR
        · exact carryB
      · exact (cnfList_sat_iff a _).1 restSat c bottom

/-- Paired counters encode an inclusive interval of true input occurrences. -/
def intervalClauses (upperBit lowerBit : Nat → Nat → α) (xs : List (Literal α))
    (lo hi : Nat) : List (CNF.Clause α) :=
  counterClauses upperBit xs hi ++ counterClauses lowerBit (xs.map negate) (xs.length-lo)

theorem intervalClauses_sat (a : α → Bool) (upperBit lowerBit : Nat → Nat → α)
    (xs : List (Literal α)) (lo hi : Nat) (lower : lo ≤ trueCount a xs)
    (upper : trueCount a xs ≤ hi)
    (hu : ∀ j t, j < xs.length → 1 ≤ t → t ≤ j → t ≤ hi →
      a (upperBit j t) = countBit a (xs.take j) t)
    (hl : ∀ j t, j < (xs.map negate).length → 1 ≤ t → t ≤ j → t ≤ xs.length-lo →
      a (lowerBit j t) = countBit a ((xs.map negate).take j) t) :
    CNF.Sat a ⟨(intervalClauses upperBit lowerBit xs lo hi).toArray⟩ := by
  have hupper := counterClauses_sat a upperBit xs hi upper hu
  have hlower := counterClauses_sat a lowerBit (xs.map negate) (xs.length-lo) (by
    have h := trueCount_negated_add a xs
    omega) hl
  apply (cnfList_sat_iff a _).2
  intro c hc
  rw [intervalClauses, List.mem_append] at hc
  exact hc.elim ((cnfList_sat_iff a _).1 hupper c) ((cnfList_sat_iff a _).1 hlower c)


/-- Rank the word in the given edge order, with the first bit most significant. -/
def wordRank (a : α → Bool) : List α → Nat
  | [] => 0
  | x::xs => (if a x then 2^xs.length else 0) + wordRank a xs

theorem wordRank_lt (a : α → Bool) (xs : List α) :
    wordRank a xs < 2^xs.length := by
  induction xs with
  | nil => simp [wordRank]
  | cons x xs ih =>
    simp only [wordRank, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- Equal-length lexicographic comparisons are integer comparisons of their ranks. -/
theorem lexGood_iff_rank (a : α → Bool) (pairs : List (α × α)) :
    lexGood a pairs ↔ wordRank a (pairs.map Prod.snd) ≤ wordRank a (pairs.map Prod.fst) := by
  induction pairs with
  | nil => simp [lexGood, wordRank]
  | cons p rest ih =>
    obtain ⟨l,r⟩ := p
    have hl := wordRank_lt a (rest.map Prod.fst)
    have hr := wordRank_lt a (rest.map Prod.snd)
    simp only [List.length_map] at hl hr
    cases ha : a l <;> cases hb : a r <;>
      simp [lexGood, wordRank, ha, hb, ih] <;> omega

/-- Every nonempty finite list of candidate edge words has a maximum rank. -/
theorem greatestWord_exists (a : α → Bool) (words : List (List α)) (hne : words ≠ []) :
    ∃ winner ∈ words, ∀ other ∈ words, wordRank a other ≤ wordRank a winner := by
  induction words with
  | nil => exact False.elim (hne rfl)
  | cons word rest ih =>
    by_cases empty : rest = []
    · subst rest
      exact ⟨word, by simp, by simp⟩
    · obtain ⟨winner, hw, hm⟩ := ih empty
      by_cases h : wordRank a word ≤ wordRank a winner
      · refine ⟨winner, by simp [hw], ?_⟩
        intro other ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact h
        · exact hm other ho
      · refine ⟨word, by simp, ?_⟩
        intro other ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact Nat.le_refl _
        · exact Nat.le_trans (hm other ho) (by omega)

def liftPairs (pairs : List (α × α)) : List ((α ⊕ Nat) × (α ⊕ Nat)) :=
  pairs.map fun (l,r) => (Sum.inl l, Sum.inl r)

def lexAssignment (a : α → Bool) (pairs : List (α × α)) : α ⊕ Nat → Bool
  | .inl v => a v
  | .inr i => (pairs.take (i+1)).all (fun p => a p.1 == a p.2)

private theorem lexGood_lift (a : α → Bool) (pairs saved : List (α × α)) :
    lexGood (lexAssignment a saved) (liftPairs pairs) ↔ lexGood a pairs := by
  induction pairs with
  | nil => simp [liftPairs, lexGood]
  | cons p rest ih =>
    obtain ⟨l,r⟩ := p
    simp [liftPairs, lexGood, lexAssignment] at ih ⊢
    rw [ih]

theorem freshLex_sat (a : α → Bool) (pairs : List (α × α)) (h : lexGood a pairs) :
    CNF.Sat (lexAssignment a pairs) ⟨(lexClauses Sum.inr none (liftPairs pairs)).toArray⟩ := by
  apply lexClauses_sat
  · intro _
    exact (lexGood_lift a pairs pairs).2 h
  · intro i
    simp [lexAssignment, lexActive, liftPairs, ← List.map_take, List.all_map, Function.comp_def]

/-- A comparison may omit any coordinate with identical identifiers. -/
theorem lexGood_filter_fixed [DecidableEq α] (a : α → Bool) (pairs : List (α × α)) :
    lexGood a (pairs.filter (fun p => !decide (p.1 = p.2))) ↔ lexGood a pairs := by
  induction pairs with
  | nil => simp [lexGood]
  | cons p rest ih =>
    obtain ⟨l,r⟩ := p
    by_cases h : l = r <;> simp [h, lexGood, ih]
end RamseyCNF
