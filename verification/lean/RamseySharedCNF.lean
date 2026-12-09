module

public import RamseyLexIntervalCNF
public import Std.Sat.CNF.Relabel

@[expose] public section

namespace RamseyCNF

open Std.Sat

variable {α : Type}

/-- A variable is a graph-side bit, a true-count bit of a signed prefix, or an
equal-prefix bit for a comparison. Counters with the same inputs share the
same Boolean meaning even if their allocated DIMACS identifiers differ. -/
inductive SharedAtom (α : Type) where
  | input : α → SharedAtom α
  | count : List (Literal α) → Nat → Nat → SharedAtom α
  | equalPrefix : List (α × α) → Nat → SharedAtom α
deriving DecidableEq

def sharedAssignment (a : α → Bool) : SharedAtom α → Bool
  | .input v => a v
  | .count xs i j => countBit a (xs.take i) j
  | .equalPrefix pairs i => (pairs.take (i+1)).all (fun p => a p.1 == a p.2)

def liftLiteral (lit : Literal α) : Literal (SharedAtom α) := (.input lit.1, lit.2)

def liftInputsShared (xs : List (Literal α)) : List (Literal (SharedAtom α)) :=
  xs.map liftLiteral

@[simp] theorem sharedAssignment_input (a : α → Bool) (v : α) :
    sharedAssignment a (.input v) = a v := rfl

@[simp] theorem literalTrue_lift (a : α → Bool) (lit : Literal α) :
    literalTrue (sharedAssignment a) (liftLiteral lit) = literalTrue a lit := rfl

@[simp] theorem trueCount_lift (a : α → Bool) (xs : List (Literal α)) :
    trueCount (sharedAssignment a) (liftInputsShared xs) = trueCount a xs := by
  simp only [trueCount, liftInputsShared, List.countP_map]
  rfl

@[simp] theorem countBit_lift_prefix (a : α → Bool) (xs : List (Literal α)) (i j : Nat) :
    countBit (sharedAssignment a) ((liftInputsShared xs).take i) j = countBit a (xs.take i) j := by
  rw [show (liftInputsShared xs).take i = liftInputsShared (xs.take i) by simp [liftInputsShared, List.map_take]]
  simp [countBit]

theorem liftInputs_negate (xs : List (Literal α)) :
    liftInputsShared (xs.map negate) = (liftInputsShared xs).map negate := by
  simp only [liftInputsShared, List.map_map]
  rfl

def liftWordPairs (pairs : List (α × α)) : List (SharedAtom α × SharedAtom α) :=
  pairs.map (fun (l,r) => (.input l, .input r))

theorem lexGood_liftWordPairs (a : α → Bool) (pairs : List (α × α)) :
    lexGood (sharedAssignment a) (liftWordPairs pairs) ↔ lexGood a pairs := by
  induction pairs with
  | nil => simp [liftWordPairs, lexGood]
  | cons p rest ih =>
    obtain ⟨l,r⟩ := p
    change lexGood (sharedAssignment a) ((.input l,.input r)::liftWordPairs rest) ↔
      lexGood a ((l,r)::rest)
    simp [lexGood, ih]

/-- A reusable local block carries exactly the graph-side condition needed to
satisfy its ordered clauses using the same shared assignment. -/
structure ModelBlock (α : Type) where
  clauses : List (CNF.Clause (SharedAtom α))
  condition : (α → Bool) → Prop
  sat : ∀ a, condition a → CNF.Sat (sharedAssignment a) ⟨clauses.toArray⟩

namespace ModelBlock

def fixed (lit : Literal α) : ModelBlock α where
  clauses := [[liftLiteral lit]]
  condition a := literalTrue a lit = true
  sat a h := by
    apply (cnfList_sat_iff _ _).2
    intro c hc
    simp only [List.mem_singleton] at hc
    subst c
    exact (clauseSat_iff_exists _ _).2 ⟨liftLiteral lit, by simp, by simpa using h⟩

def triangle (color : Bool) (x y z t : α) : ModelBlock α where
  clauses := (triangleBlock color (.input x) (.input y) (.input z) (.input t)).clauses.toList
  condition a := a t = triangleValue a color x y z
  sat a h := by
    simp only [Array.toArray_toList]
    exact (triangleBlock_sat_iff _ color _ _ _ _).2 h

def upper (xs : List (Literal α)) (cap : Nat) : ModelBlock α where
  clauses := counterClauses (.count xs) (liftInputsShared xs) cap
  condition a := trueCount a xs ≤ cap
  sat a h := by
    apply counterClauses_sat
    · simpa using h
    · intro i j _ _ _ _
      simp [sharedAssignment]

def guardedUpper (xs : List (Literal α)) (cap : Nat) (gate : Literal α) : ModelBlock α where
  clauses := guardedCounterClauses (.count xs) (liftInputsShared xs) cap (liftLiteral gate)
  condition a := literalTrue a gate = true → trueCount a xs ≤ cap
  sat a h := by
    apply guardedCounter_sat
    · intro active
      simpa using h (by simpa using active)
    · intro _ i j _ _ _ _
      simp [sharedAssignment]

def between (xs : List (Literal α)) (lo hi : Nat) : ModelBlock α where
  clauses := intervalClauses (.count xs) (.count (xs.map negate)) (liftInputsShared xs) lo hi
  condition a := lo ≤ trueCount a xs ∧ trueCount a xs ≤ hi
  sat a h := by
    apply intervalClauses_sat
    · simpa using h.1
    · simpa using h.2
    · intro i j _ _ _ _
      simp [sharedAssignment]
    · intro i j _ _ _ _
      rw [← liftInputs_negate]
      simp [sharedAssignment]

def spine (edge zero : α) (pages endpoints : List α) : ModelBlock α where
  clauses := structuralSpineClauses (.input edge) (.input zero)
    (pages.map SharedAtom.input) (endpoints.map SharedAtom.input)
  condition a := a zero = zeroSpineValue a edge pages ∧
    ∀ high ∈ endpoints, a high = true → a edge = true → pages.any a = true →
      2 ≤ trueCount a (pages.map (·,true))
  sat a h := by
    apply structuralSpineClauses_sat
    · simpa [zeroSpineValue, List.any_map, Function.comp_def] using h.1
    · intro high hh active red seen
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hh
      have hseen : pages.any a = true := by
        simpa [List.any_map, Function.comp_def] using seen
      have hc := h.2 v hv active red hseen
      have eq : (pages.map SharedAtom.input).map (·,true) =
          liftInputsShared (pages.map (·,true)) := by
        simp only [liftInputsShared, List.map_map]
        rfl
      rw [eq]
      simpa using hc

def highDegree (xs : List (Literal α)) (target : Nat) (flag : α) : ModelBlock α where
  clauses := highDegreeClauses (.count xs) (.count (xs.map negate)) (liftInputsShared xs) target (.input flag)
  condition a := 1 ≤ target ∧ trueCount a xs ≤ target ∧ a flag = decide (trueCount a xs = target)
  sat a h := by
    apply highDegreeClauses_sat
    · exact h.1
    · simpa using h.2.1
    · simpa using h.2.2
    · intro i j _ _ _ _
      simp [sharedAssignment]
    · intro i j _ _ _ _
      rw [← liftInputs_negate]
      simp [sharedAssignment]

def twoZeros (xs : List (Literal α)) (flag : α) : ModelBlock α where
  clauses := exactlyTwoZeroClauses (.count xs) (liftInputsShared xs) (.input flag)
  condition a := a flag = true → trueCount a xs = 2
  sat a h := by
    apply exactlyTwoZeroClauses_sat
    · intro active
      simpa using h active
    · intro i j _ _ _ _
      simp [sharedAssignment]

def lex (pairs : List (α × α)) : ModelBlock α where
  clauses := lexClauses (.equalPrefix pairs) none (liftWordPairs pairs)
  condition a := lexGood a pairs
  sat a h := by
    apply lexClauses_sat
    · intro _
      exact (lexGood_liftWordPairs a pairs).2 h
    · intro i
      simp [sharedAssignment, lexActive, liftWordPairs, ← List.map_take, List.all_map, Function.comp_def]

end ModelBlock

def encodeBlocks (blocks : List (ModelBlock α)) : CNF (SharedAtom α) :=
  ⟨(blocks.flatMap ModelBlock.clauses).toArray⟩

/-- Assemble any number of blocks without allocating separate assignments. -/
theorem encodeBlocks_sat (a : α → Bool) (blocks : List (ModelBlock α))
    (h : ∀ block ∈ blocks, block.condition a) : CNF.Sat (sharedAssignment a) (encodeBlocks blocks) := by
  apply (cnfList_sat_iff _ _).2
  intro c hc
  obtain ⟨block, hm, hclause⟩ := List.mem_flatMap.mp hc
  exact (cnfList_sat_iff _ _).1 (block.sat a (h block hm)) c hclause

/-- A concrete numbered clause list may be decoded to semantic variables.
No injectivity of the decoder is required, because the assignment is composed
with it. Unused identifiers impose no further constraint. -/
theorem numberedFormula_sat (a : α → Bool) (blocks : List (ModelBlock α)) (f : CNF Nat)
    (decode : Nat → SharedAtom α)
    (encoded : CNF.relabel decode f = encodeBlocks blocks)
    (h : ∀ block ∈ blocks, block.condition a) :
    CNF.Sat (sharedAssignment a ∘ decode) f := by
  rw [CNF.sat_def, ← CNF.eval_relabel, encoded, ← CNF.sat_def]
  exact encodeBlocks_sat a blocks h

theorem numberedFormula_clauses (a : α → Bool) (blocks : List (ModelBlock α)) (f : CNF Nat)
    (decode : Nat → SharedAtom α)
    (encoded : CNF.relabel decode f = encodeBlocks blocks)
    (h : ∀ block ∈ blocks, block.condition a) :
    ∃ model, ∀ c ∈ f.clauses, CNF.Clause.eval model c = true :=
  ⟨sharedAssignment a ∘ decode, Array.all_eq_true_iff_forall_mem.mp
    (numberedFormula_sat a blocks f decode encoded h)⟩



/-- Clausewise attachment is enough for the certificate-facing API. The
decoded numeric clauses may appear in any order and may be repeated. -/
theorem numberedFormula_of_clause_decode (a : α → Bool) (blocks : List (ModelBlock α))
    (f : CNF Nat) (decode : Nat → SharedAtom α)
    (encoded : ∀ c ∈ f.clauses, CNF.Clause.relabel decode c ∈ (encodeBlocks blocks).clauses)
    (h : ∀ block ∈ blocks, block.condition a) :
    ∃ model, ∀ c ∈ f.clauses, CNF.Clause.eval model c = true := by
  refine ⟨sharedAssignment a ∘ decode, ?_⟩
  have hsat := Array.all_eq_true_iff_forall_mem.mp (encodeBlocks_sat a blocks h)
  intro clause hc
  simpa only [CNF.Clause.eval_relabel] using hsat _ (encoded clause hc)
/-- Graph-side bits for an ordinary, already labelled red-blue colouring. -/
inductive GraphAtom (V : Type) where
  | edge : V → V → GraphAtom V
  | triangle : Bool → V → V → V → GraphAtom V
  | zeroRedPages : V → V → GraphAtom V
  | degreeTen : V → GraphAtom V
deriving DecidableEq

section Graph

variable {V : Type} [DecidableEq V]

def otherVertices (vertices : List V) (u : V) : List V :=
  vertices.filter (fun v => decide (v ≠ u))

def thirdVertices (vertices : List V) (u v : V) : List V :=
  vertices.filter (fun w => decide (w ≠ u ∧ w ≠ v))

def graphAssignment (vertices : List V) (red : V → V → Bool) : GraphAtom V → Bool
  | .edge u v => red u v
  | .triangle color u v w =>
      (red u v == color) && (red u w == color) && (red v w == color)
  | .zeroRedPages u v => red u v && !(thirdVertices vertices u v |>.any (fun w => red u w && red v w))
  | .degreeTen u => decide ((otherVertices vertices u).countP (red u) = 10)

def graphDegreeInputs (vertices : List V) (u : V) : List (Literal (GraphAtom V)) :=
  (otherVertices vertices u).map (fun v => (.edge u v,true))

def graphPageInputs (vertices : List V) (color : Bool) (u v : V) : List (GraphAtom V) :=
  (thirdVertices vertices u v).map (GraphAtom.triangle color u v)

theorem graphTriangle_condition (vertices : List V) (red : V → V → Bool)
    (color : Bool) (u v w : V) :
    (ModelBlock.triangle color (.edge u v) (.edge u w) (.edge v w) (.triangle color u v w)).condition
      (graphAssignment vertices red) := rfl

theorem graphDegree_flag (vertices : List V) (red : V → V → Bool) (u : V) :
    graphAssignment vertices red (.degreeTen u) =
      decide (trueCount (graphAssignment vertices red) (graphDegreeInputs vertices u) = 10) := by
  simp [graphAssignment, graphDegreeInputs, trueCount, List.countP_map, Function.comp_def, literalTrue]

theorem graphZero_flag (vertices : List V) (red : V → V → Bool) (u v : V) :
    graphAssignment vertices red (.zeroRedPages u v) =
      zeroSpineValue (graphAssignment vertices red) (.edge u v) (graphPageInputs vertices true u v) := by
  cases h : red u v <;>
    simp [graphAssignment, zeroSpineValue, graphPageInputs, List.any_map, Function.comp_def, h]


theorem graphHighDegree_condition (vertices : List V) (red : V → V → Bool) (u : V)
    (bound : trueCount (graphAssignment vertices red) (graphDegreeInputs vertices u) ≤ 10) :
    (ModelBlock.highDegree (graphDegreeInputs vertices u) 10 (.degreeTen u)).condition
      (graphAssignment vertices red) :=
  ⟨by decide, bound, graphDegree_flag vertices red u⟩

theorem graphSpine_condition (vertices : List V) (red : V → V → Bool) (u v : V)
    (htwo : ∀ high ∈ [.degreeTen u, .degreeTen v],
      graphAssignment vertices red high = true → red u v = true →
      (graphPageInputs vertices true u v).any (graphAssignment vertices red) = true →
      2 ≤ trueCount (graphAssignment vertices red) ((graphPageInputs vertices true u v).map (·,true))) :
    (ModelBlock.spine (.edge u v) (.zeroRedPages u v) (graphPageInputs vertices true u v)
        [.degreeTen u,.degreeTen v]).condition (graphAssignment vertices red) :=
  ⟨graphZero_flag vertices red u v, htwo⟩
end Graph
end RamseyCNF
