module

public import RamseyCNFBridge

@[expose] public section

namespace RamseyCNF

open Std.Sat

variable {α : Type}

theorem clauseSat_iff_exists (a : α → Bool) (clause : CNF.Clause α) :
    clauseSat a clause ↔ ∃ lit ∈ clause, literalTrue a lit = true := by
  simp [clauseSat, CNF.Clause.eval, literalTrue]

theorem cnfList_sat_iff (a : α → Bool) (clauses : List (CNF.Clause α)) :
    CNF.Sat a ⟨clauses.toArray⟩ ↔ ∀ c ∈ clauses, clauseSat a c := by
  unfold CNF.Sat CNF.eval clauseSat
  simp

/-- `three_low_sat.bound` puts the complement of the gating literal last. -/
def guardedCounterClauses (bit : Nat → Nat → α) (xs : List (Literal α)) (cap : Nat)
    (gate : Literal α) : List (CNF.Clause α) :=
  (counterClauses bit xs cap).map (fun clause => clause ++ [negate gate])

theorem guardedCounter_sat (a : α → Bool) (bit : Nat → Nat → α) (xs : List (Literal α))
    (cap : Nat) (gate : Literal α) (hcap : literalTrue a gate = true → trueCount a xs ≤ cap)
    (hbit : literalTrue a gate = true → ∀ j t, j < xs.length → 1 ≤ t → t ≤ j → t ≤ cap →
      a (bit j t) = countBit a (xs.take j) t) :
    CNF.Sat a ⟨(guardedCounterClauses bit xs cap gate).toArray⟩ := by
  apply (cnfList_sat_iff a _).2
  intro c hc
  obtain ⟨base, hb, rfl⟩ := List.mem_map.mp hc
  apply (clauseSat_iff_exists a _).2
  cases hg : literalTrue a gate
  · exact ⟨negate gate, by simp, by simp [hg]⟩
  · have hsat := counterClauses_sat a bit xs cap (hcap hg) (hbit hg)
    have hs := (cnfList_sat_iff a _).1 hsat base hb
    obtain ⟨lit, hm, ht⟩ := (clauseSat_iff_exists a _).1 hs
    exact ⟨lit, List.mem_append_left _ hm, ht⟩

/-- Number of true occurrences left after an individual input is omitted. -/
theorem trueCount_omit (a : α → Bool) (xs : List (Literal α)) (i : Fin xs.length) :
    trueCount a (xs.take i.val ++ xs.drop (i.val+1)) +
      (if literalTrue a xs[i.val] then 1 else 0) = trueCount a xs := by
  have h := congrArg (trueCount a) (List.take_append_drop (i.val+1) xs)
  rw [List.take_succ_eq_append_getElem i.isLt] at h
  simp only [trueCount, List.countP_append, List.countP_cons, List.countP_nil] at h ⊢
  omega

/-- Prefix guards, then all literals except the chosen occurrence, in input order. -/
def atLeastTwoClauses (guards xs : List (Literal α)) : List (CNF.Clause α) :=
  (List.finRange xs.length).map (fun i => guards ++ xs.take i.val ++ xs.drop (i.val+1))

theorem guardedAtLeastTwo_sat (a : α → Bool) (guards xs : List (Literal α))
    (h : (∀ lit ∈ guards, literalTrue a lit = false) → 2 ≤ trueCount a xs) :
    CNF.Sat a ⟨(atLeastTwoClauses guards xs).toArray⟩ := by
  classical
  apply (cnfList_sat_iff a _).2
  intro c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  apply (clauseSat_iff_exists a _).2
  by_cases hsome : ∃ lit ∈ guards, literalTrue a lit = true
  · obtain ⟨lit, hm, ht⟩ := hsome
    exact ⟨lit, by simp [hm], ht⟩
  · have hn : ∀ lit ∈ guards, literalTrue a lit = false := by
      intro lit hm
      cases hl : literalTrue a lit
      · rfl
      · exact False.elim (hsome ⟨lit, hm, hl⟩)
    have hcount := h hn
    have ho := trueCount_omit a xs i
    have hp : 0 < trueCount a (xs.take i.val ++ xs.drop (i.val+1)) := by
      split at ho <;> omega
    obtain ⟨lit, hm, ht⟩ := List.countP_pos_iff.mp hp
    refine ⟨lit, ?_, ht⟩
    simpa only [List.append_assoc, List.mem_append] using Or.inr (List.mem_append.mp hm)

def zeroSpineValue (a : α → Bool) (edge : α) (pages : List α) : Bool :=
  a edge && !(pages.any a)

def zeroSpineClauses (edge zero : α) (pages : List α) : List (CNF.Clause α) :=
  [[(zero,false),(edge,true)], [(edge,false),(zero,true)] ++ pages.map (·, true)] ++
    pages.map (fun p => [(zero,false),(p,false)])

theorem zeroSpineClauses_sat (a : α → Bool) (edge zero : α) (pages : List α)
    (hz : a zero = zeroSpineValue a edge pages) :
    CNF.Sat a ⟨(zeroSpineClauses edge zero pages).toArray⟩ := by
  apply (cnfList_sat_iff a _).2
  intro c hc
  rw [zeroSpineClauses, List.mem_append] at hc
  rcases hc with hm | hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · cases he : a edge <;> simp [clauseSat, CNF.Clause.eval, hz, zeroSpineValue, he]
    · cases he : a edge <;> cases hp : pages.any a <;>
        simp [clauseSat, CNF.Clause.eval, hz, zeroSpineValue, he, hp, List.any_map,
          Function.comp_def]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    cases hpage : a p
    · simp [clauseSat, CNF.Clause.eval, hpage]
    · have hseen : pages.any a = true := List.any_eq_true.mpr ⟨p, hp, hpage⟩
      simp [clauseSat, CNF.Clause.eval, hz, zeroSpineValue, hseen]

def spineGuards (edge zero high : α) : List (Literal α) :=
  [(high,false),(edge,false),(zero,true)]

/-- The block emitted for one spine by `all_ten_pages.structural_constraints`. -/
def structuralSpineClauses (edge zero : α) (pages endpoints : List α) : List (CNF.Clause α) :=
  zeroSpineClauses edge zero pages ++ endpoints.flatMap (fun high =>
    atLeastTwoClauses (spineGuards edge zero high) (pages.map (·,true)))

theorem structuralSpineClauses_sat (a : α → Bool) (edge zero : α) (pages endpoints : List α)
    (hz : a zero = zeroSpineValue a edge pages)
    (hpages : ∀ high ∈ endpoints, a high = true → a edge = true → pages.any a = true →
      2 ≤ trueCount a (pages.map (·,true))) :
    CNF.Sat a ⟨(structuralSpineClauses edge zero pages endpoints).toArray⟩ := by
  apply (cnfList_sat_iff a _).2
  intro c hc
  rw [structuralSpineClauses, List.mem_append] at hc
  rcases hc with hzero | hedges
  · exact (cnfList_sat_iff a _).1 (zeroSpineClauses_sat a edge zero pages hz) c hzero
  · obtain ⟨high, hh, hclause⟩ := List.mem_flatMap.mp hedges
    apply (cnfList_sat_iff a _).1 (guardedAtLeastTwo_sat a _ _ ?_) c hclause
    intro hn
    have ha := hn (high,false) (by simp [spineGuards])
    have he := hn (edge,false) (by simp [spineGuards])
    have hzero := hn (zero,true) (by simp [spineGuards])
    have active : a high = true := by simpa [literalTrue] using ha
    have red : a edge = true := by simpa [literalTrue] using he
    have nonzero : pages.any a = true := by
      simpa [literalTrue, hz, zeroSpineValue, red] using hzero
    exact hpages high hh active red nonzero


theorem trueCount_negated_add (a : α → Bool) (xs : List (Literal α)) :
    trueCount a (xs.map negate) + trueCount a xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [trueCount, List.map_cons, List.countP_cons, List.length_cons] at ih ⊢
    rw [literalTrue_negate]
    simp only [List.countP_map] at ih
    cases literalTrue a x <;> simp <;> omega

/-- Up to the known global degree cap, the flag is equivalent to degree
exactly `target`. The complement counter uses its own auxiliary variables. -/
def highDegreeClauses (lowBit highBit : Nat → Nat → α) (inputs : List (Literal α))
    (target : Nat) (high : α) : List (CNF.Clause α) :=
  guardedCounterClauses lowBit inputs (target-1) (high,false) ++
    guardedCounterClauses highBit (inputs.map negate) (inputs.length-target) (high,true)

theorem highDegreeClauses_sat (a : α → Bool) (lowBit highBit : Nat → Nat → α)
    (inputs : List (Literal α)) (target : Nat) (high : α)
    (hpos : 1 ≤ target) (hcap : trueCount a inputs ≤ target)
    (hhigh : a high = decide (trueCount a inputs = target))
    (hlo : ∀ j t, j < inputs.length → 1 ≤ t → t ≤ j → t ≤ target-1 →
      a (lowBit j t) = countBit a (inputs.take j) t)
    (hhi : ∀ j t, j < (inputs.map negate).length → 1 ≤ t → t ≤ j → t ≤ inputs.length-target →
      a (highBit j t) = countBit a ((inputs.map negate).take j) t) :
    CNF.Sat a ⟨(highDegreeClauses lowBit highBit inputs target high).toArray⟩ := by
  have lo := guardedCounter_sat a lowBit inputs (target-1) (high,false) (by
    intro hg
    have low : a high = false := by simpa [literalTrue] using hg
    have hlt : trueCount a inputs ≠ target := by simpa [hhigh] using low
    omega) (fun _ => hlo)
  have hi := guardedCounter_sat a highBit (inputs.map negate) (inputs.length-target) (high,true) (by
    intro hg
    have active : a high = true := by simpa [literalTrue] using hg
    have eq : trueCount a inputs = target := by simpa [hhigh] using active
    have hc := trueCount_negated_add a inputs
    omega) (fun _ => hhi)
  apply (cnfList_sat_iff a _).2
  intro c hc
  rw [highDegreeClauses, List.mem_append] at hc
  exact hc.elim ((cnfList_sat_iff a _).1 lo c) ((cnfList_sat_iff a _).1 hi c)

/-- A high vertex must have exactly two red incident spines with zero pages. -/
def exactlyTwoZeroClauses (bit : Nat → Nat → α) (zeros : List (Literal α))
    (high : α) : List (CNF.Clause α) :=
  guardedCounterClauses bit zeros 2 (high,true) ++ atLeastTwoClauses [(high,false)] zeros

theorem exactlyTwoZeroClauses_sat (a : α → Bool) (bit : Nat → Nat → α)
    (zeros : List (Literal α)) (high : α) (hcount : a high = true → trueCount a zeros = 2)
    (hbit : ∀ j t, j < zeros.length → 1 ≤ t → t ≤ j → t ≤ 2 →
      a (bit j t) = countBit a (zeros.take j) t) :
    CNF.Sat a ⟨(exactlyTwoZeroClauses bit zeros high).toArray⟩ := by
  have upper := guardedCounter_sat a bit zeros 2 (high,true) (by
    intro hg
    have active : a high = true := by simpa [literalTrue] using hg
    simp [hcount active]) (fun _ => hbit)
  have lower := guardedAtLeastTwo_sat a [(high,false)] zeros (by
    intro hn
    have active : a high = true := by simpa [literalTrue] using hn (high,false) (by simp)
    simp [hcount active])
  apply (cnfList_sat_iff a _).2
  intro c hc
  rw [exactlyTwoZeroClauses, List.mem_append] at hc
  exact hc.elim ((cnfList_sat_iff a _).1 upper c) ((cnfList_sat_iff a _).1 lower c)
end RamseyCNF
