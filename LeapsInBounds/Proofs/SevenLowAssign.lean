module

public import LeapsInBounds.Proofs.SevenLow.CaseCNF

@[expose] public section

/-!
# From the cell's constraints to a model of the cell's formula

`CaseCNF` transcribes the generator `exact/seven.py:case_formula`: from the low graph's
seven vertex masks and the eighteen attachment groups it builds the clause list that the
archived certificate refutes.  This module proves the *other* half of that bridge — that the
formula says what the graph means.

The statement is the one `CellModels.realize` needs: given an assignment of the `153` pair
variables satisfying the counting constraints the graph imposes, there is a full assignment
of every `cellCNF` variable — auxiliary counter variables included — under which every
clause is true.  No graph appears here; the counting hypotheses are equations between
`Nat`s, so the graph side only has to produce them.

## The counter's meaning

The counter is a forward sequential counter (`exact/general.py:at_most`).  `CaseCNF.caseBuild`
allocates its auxiliary variables and keeps the assignment it gives them in the state's `md`
field: the entry `q[i,j]` gets the value "at least `j` of the first `i` literals hold".  The
Sinz argument then says every clause a row emits is true, provided the number of literals
that actually hold stays within the bound.  That is `rowFrom_ok`, and it is where the work
is; everything above it is bookkeeping over the `foldl` that walks the eighteen vertices.

## Reading the model off the builder

`caseBuildWith_ok` composes the per-row argument over the eighteen vertices, and
`exists_model` converts "every clause is true" into `CNF.eval`.  Nothing here decides
anything: the model is a function `Nat → Bool`, produced by the same recursion that produces
the clause list.
-/

namespace LeapsInBounds.Proofs.SevenLow.Assign

open Std.Sat
open LeapsInBounds.Proofs.Rup
open LeapsInBounds.Proofs.SevenLow.CaseCNF

/-! ### De-duplication does not change satisfaction -/

theorem litEq_iff {x y : Lit} : litEq x y = true ↔ x = y := by
  obtain ⟨u, b⟩ := x
  obtain ⟨v, c⟩ := y
  simp [litEq, Bool.and_eq_true, beq_iff_eq]

theorem memLit_spec {l : Lit} {c : Clause} (h : memLit l c = true) :
    ∃ m ∈ c, litEq m l = true := by
  unfold memLit at h
  exact List.any_eq_true.mp h

theorem dedup_subset (c : Clause) : ∀ {x : Lit}, x ∈ dedup c → x ∈ c := by
  induction c with
  | nil => intro x h; simp [dedup] at h
  | cons l ls ih =>
    intro x h
    rw [show dedup (l :: ls) =
        (if memLit l (dedup ls) then dedup ls else l :: dedup ls) from rfl] at h
    by_cases hmem : memLit l (dedup ls) = true
    · rw [if_pos hmem] at h
      exact List.mem_cons_of_mem _ (ih h)
    · rw [if_neg hmem] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h')

theorem dedup_covers (c : Clause) : ∀ {l : Lit}, l ∈ c → ∃ m ∈ dedup c, litEq l m = true := by
  induction c with
  | nil => intro l h; simp at h
  | cons l0 ls ih =>
    intro l h
    rw [show dedup (l0 :: ls) =
        (if memLit l0 (dedup ls) then dedup ls else l0 :: dedup ls) from rfl]
    by_cases hmem : memLit l0 (dedup ls) = true
    · rw [if_pos hmem]
      rcases List.mem_cons.mp h with he | h'
      · obtain ⟨m, hm, hml⟩ := memLit_spec hmem
        exact ⟨m, hm, by rw [he]; exact litEq_iff.mpr (litEq_iff.mp hml).symm⟩
      · exact ih h'
    · rw [if_neg hmem]
      rcases List.mem_cons.mp h with he | h'
      · exact ⟨l0, List.mem_cons_self .., by rw [he]; exact litEq_iff.mpr rfl⟩
      · obtain ⟨m, hm, hml⟩ := ih h'
        exact ⟨m, List.mem_cons_of_mem _ hm, hml⟩

theorem holdsB_eq_true_iff (p : Nat → Bool) (c : Clause) :
    (holdsB p c = true) ↔ (∃ l ∈ c, (p l.1 == l.2) = true) := by
  unfold holdsB
  exact List.any_eq_true

theorem holdsB_dedup (p : Nat → Bool) (c : Clause) : holdsB p (dedup c) = holdsB p c := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨m, hm, hv⟩ := (holdsB_eq_true_iff p (dedup c)).mp h
    exact (holdsB_eq_true_iff p c).mpr ⟨m, dedup_subset c hm, hv⟩
  · intro h
    obtain ⟨l, hl, hv⟩ := (holdsB_eq_true_iff p c).mp h
    obtain ⟨m, hm, he⟩ := dedup_covers c hl
    exact (holdsB_eq_true_iff p (dedup c)).mpr ⟨m, hm, by rw [← litEq_iff.mp he]; exact hv⟩

/-! ### Agreement below a bound

The auxiliary variables are always fresh: the counter allocates `q[i,j]` at `nv + 1` and no
earlier clause mentions it.  So the assignment below `nv` never changes, and a clause whose
literals are all below `nv` keeps its truth value.  `ClauseLe` is what records that every
collected clause is below `nv`; it is the invariant that lets `InvB` survive an allocation. -/

/-- Satisfaction only looks at the variables the clause mentions. -/
theorem holdsB_congr {p q : Nat → Bool} {c : Clause}
    (h : ∀ l ∈ c, q l.1 = p l.1) : holdsB q c = holdsB p c := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hq
    obtain ⟨l, hl, hv⟩ := (holdsB_eq_true_iff q c).mp hq
    exact (holdsB_eq_true_iff p c).mpr ⟨l, hl, by rw [← h l hl]; exact hv⟩
  · intro hp
    obtain ⟨l, hl, hv⟩ := (holdsB_eq_true_iff p c).mp hp
    exact (holdsB_eq_true_iff q c).mpr ⟨l, hl, by rw [h l hl]; exact hv⟩

theorem upd_self (f : Nat → Bool) (v : Nat) (x : Bool) : upd f v x v = x := by
  simp [upd]

theorem upd_ne (f : Nat → Bool) {v w : Nat} (h : w ≠ v) (x : Bool) : upd f v x w = f w := by
  simp [upd, h]

/-! ### The invariants -/

/-- The literal holds under `p`. -/
def litTrue (p : Nat → Bool) (l : Lit) : Bool := p l.1 == l.2

theorem litTrue_neg (p : Nat → Bool) (l : Lit) : litTrue p (neg l) = !litTrue p l := by
  unfold litTrue neg
  cases p l.1 <;> cases l.2 <;> rfl

/-- How many of the literals hold. -/
def countTrue (p : Nat → Bool) (l : List Lit) : Nat := (l.filter (litTrue p)).length

/-- Every clause collected so far is true under the current assignment. -/
def InvB (st : St) : Prop := ∀ c ∈ st.acc, holdsB st.md c = true

/-- Every literal of every collected clause is an allocated variable, so it reads the same
before and after a fresh allocation. -/
def ClauseLe (st : St) : Prop := ∀ c ∈ st.acc, ∀ l ∈ c, l.1 ≤ st.nv

/-- Every entry `(j, v)` of `e` has `v` carrying the value "at least `j` of the current prefix
hold", exactly.  This is the form the next row needs: it both bounds `j` by the count and
recovers `j - 1 ≤ sp` from `q[prev,j-1]`. -/
def RowPrec (e : List (Nat × Nat)) (st : St) (s : Nat) : Prop :=
  ∀ (j v : Nat), (j, v) ∈ e → st.md v = decide (j ≤ s)

/-- `e` has an entry for every `j` in `[lo, hi]`. -/
def Covered (e : List (Nat × Nat)) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j ≤ hi → ∃ v, (j, v) ∈ e

/-- Every variable mentioned by `e` has been allocated. -/
def VarOk (e : List (Nat × Nat)) (st : St) : Prop := ∀ (j v : Nat), (j, v) ∈ e → v ≤ st.nv

theorem invB_emit (st : St) (c : Clause) (h : InvB st) (hc : holdsB st.md c = true) :
    InvB (emit st c) := by
  intro d hd
  rw [show (emit st c).acc = dedup c :: st.acc from rfl] at hd
  rw [show (emit st c).md = st.md from rfl]
  rcases List.mem_cons.mp hd with rfl | hd
  · rw [holdsB_dedup]; exact hc
  · exact h d hd

theorem clauseLe_emit (st : St) (c : Clause) (h : ClauseLe st) (hc : ∀ l ∈ c, l.1 ≤ st.nv) :
    ClauseLe (emit st c) := by
  intro d hd l hl
  rw [show (emit st c).acc = dedup c :: st.acc from rfl] at hd
  rw [show (emit st c).nv = st.nv from rfl]
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hc l (dedup_subset c hl)
  · exact h d hd l hl

theorem invB_upd (st : St) (v : Nat) (x : Bool) (hlt : st.nv < v)
    (hcl : ClauseLe st) (hinv : InvB st) :
    InvB { st with nv := v, md := upd st.md v x } := by
  intro c hc
  have h1 : ∀ l ∈ c, l.1 ≤ st.nv := hcl c hc
  have h3 : ∀ l ∈ c, upd st.md v x l.1 = st.md l.1 := by
    intro l hl
    exact upd_ne st.md (by have := h1 l hl; omega) x
  rw [holdsB_congr h3]
  exact hinv c hc

theorem clauseLe_upd (st : St) (v : Nat) (x : Bool) (hlt : st.nv ≤ v) (hcl : ClauseLe st) :
    ClauseLe { st with nv := v, md := upd st.md v x } := by
  intro c hc l hl
  exact Nat.le_trans (hcl c hc l hl) hlt

theorem rowPrec_entryLe {e : List (Nat × Nat)} {st : St} {s : Nat} (h : RowPrec e st s) :
    ∀ (j v : Nat), (j, v) ∈ e → st.md v = true → j ≤ s := by
  intro j v hv hm
  rw [h j v hv] at hm
  exact of_decide_eq_true hm

theorem varOk_mono {e : List (Nat × Nat)} {st t : St} (h : VarOk e st) (hle : st.nv ≤ t.nv) :
    VarOk e t := fun j v hv => Nat.le_trans (h j v hv) hle

theorem look_mem : ∀ {e : List (Nat × Nat)} {j v : Nat}, look e j = some v → (j, v) ∈ e := by
  intro e
  induction e with
  | nil => intro j v h; simp [look] at h
  | cons p ps ih =>
    intro j v h
    obtain ⟨k, w⟩ := p
    by_cases hk : k = j
    · rw [show look ((k, w) :: ps) j = some w from by simp [look, hk]] at h
      have hwv : w = v := Option.some.inj h
      subst hk
      rw [← hwv]
      exact List.mem_cons_self ..
    · rw [show look ((k, w) :: ps) j = look ps j from by simp [look, hk]] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem look_of_mem : ∀ {e : List (Nat × Nat)} {j v : Nat}, (j, v) ∈ e →
    ∃ w, look e j = some w := by
  intro e
  induction e with
  | nil => intro j v h; simp at h
  | cons p ps ih =>
    intro j v h
    obtain ⟨k, w⟩ := p
    rcases List.mem_cons.mp h with he | h'
    · obtain ⟨hjk, hvk⟩ := (Prod.mk.injEq j v k w).mp he
      subst hjk
      rw [← hvk]
      exact ⟨v, by simp [look]⟩
    · obtain ⟨u, hu⟩ := ih h'
      by_cases hk : k = j
      · exact ⟨w, by simp [look, hk]⟩
      · exact ⟨u, by
          rw [show look ((k, w) :: ps) j = look ps j from by simp [look, hk]]
          exact hu⟩

/-! ### Counting is stable below the allocation bound -/

theorem countTrue_zero {p : Nat → Bool} {l : List Lit} (h : countTrue p l = 0) :
    ∀ x ∈ l, litTrue p x = false := by
  intro x hx
  have : (l.filter (litTrue p)).length = 0 := h
  cases hl : litTrue p x with
  | false => rfl
  | true =>
    have hmem : x ∈ l.filter (litTrue p) := List.mem_filter.mpr ⟨hx, hl⟩
    rw [List.length_eq_zero_iff.mp this] at hmem
    exact absurd hmem (List.not_mem_nil)

theorem countTrue_congr {p q : Nat → Bool} {l : List Lit}
    (h : ∀ x ∈ l, q x.1 = p x.1) : countTrue q l = countTrue p l := by
  unfold countTrue litTrue
  congr 1
  apply List.filter_congr
  intro x hx
  rw [h x hx]

theorem countTrue_le_total {p : Nat → Bool} {l : List Lit} (h : countTrue p l ≤ 0) :
    ∀ x ∈ l, litTrue p x = false := countTrue_zero (by omega)

/-! ### One row of the counter -/

/-- `q[i,j]` is true exactly when `j ≤ s`, so a clause `(p, false) ∨ (v, true)` is true as
soon as `md p = true` implies `j ≤ s`. -/
theorem row_cover_clause (st : St) (p v j s : Nat)
    (hv : st.md v = decide (j ≤ s)) (hp : st.md p = true → j ≤ s) :
    holdsB st.md [(p, false), (v, true)] = true := by
  unfold holdsB
  by_cases h : st.md p = true
  · have := hp h
    simp [hv, decide_eq_true this]
  · simp [h]

theorem row_self_clause (st : St) (l : Lit) (v j s : Nat)
    (hv : st.md v = decide (j ≤ s)) (hl : litTrue st.md l = true → j ≤ s) :
    holdsB st.md [neg l, (v, true)] = true := by
  unfold holdsB
  by_cases h : litTrue st.md l = true
  · have := hl h
    simp [hv, decide_eq_true this]
  · have hn : litTrue st.md (neg l) = true := by
      rw [litTrue_neg]
      simpa using h
    exact List.any_eq_true.mpr ⟨neg l, List.mem_cons_self .., hn⟩

theorem row_chain_clause (st : St) (l : Lit) (p v j s sp : Nat)
    (hv : st.md v = decide (j ≤ s))
    (hp : st.md p = decide (j - 1 ≤ sp))
    (_hsp : sp ≤ s) (hlt : litTrue st.md l = true → sp < s)
    (hj : 2 ≤ j) :
    holdsB st.md [neg l, (p, false), (v, true)] = true := by
  unfold holdsB
  by_cases hl : litTrue st.md l = true
  · have hs : sp < s := hlt hl
    have hstep : j - 1 ≤ sp → j ≤ s := by omega
    by_cases hpv : st.md p = true
    · have h1 : j - 1 ≤ sp := by simpa [hp, decide_eq_true_iff] using hpv
      simp [hv, decide_eq_true (hstep h1)]
    · simp [hpv]
  · have hn : litTrue st.md (neg l) = true := by
      rw [litTrue_neg]
      simpa using hl
    exact List.any_eq_true.mpr ⟨neg l, List.mem_cons_self .., hn⟩

/-! ### The three emissions of one step, each on its own

`rowStep` is `stepProp ∘ stepConflict` around the allocation of `q[i,j]`, so the Sinz
argument splits into "the conflict clause is true" and "the two propagation clauses are
true".  Both only need the assignment of the *previous* row to be precise at `sp` and the
count `s` of the current prefix to be at least `sp`. -/

theorem stepConflict_nv (st : St) (prev : List (Nat × Nat)) (v j : Nat) :
    (stepConflict st prev v j).nv = st.nv := by
  cases h : look prev j with
  | none => simp [stepConflict, h]
  | some p => simp [stepConflict, h, emit]

theorem stepConflict_md (st : St) (prev : List (Nat × Nat)) (v j : Nat) :
    ∀ w, (stepConflict st prev v j).md w = st.md w := by
  intro w
  cases h : look prev j with
  | none => simp [stepConflict, h]
  | some p => simp [stepConflict, h, emit]

/-- At `j = 1` the row entry emits the single propagation clause. -/
theorem stepProp_eq_one (st : St) (l : Lit) (prev : List (Nat × Nat)) (v j : Nat)
    (hj : j = 1) : stepProp st l prev v j = emit st [neg l, (v, true)] := by
  unfold stepProp
  rw [if_pos hj]

/-- Above `j = 1` the row entry emits the chained propagation clause, against the entry of
the previous row at `j - 1`. -/
theorem stepProp_eq_chain (st : St) (l : Lit) (prev : List (Nat × Nat)) (v j p : Nat)
    (hj : ¬ j = 1) (hp : look prev (j - 1) = some p) :
    stepProp st l prev v j = emit st [neg l, (p, false), (v, true)] := by
  unfold stepProp
  rw [if_neg hj]
  simp [hp]

theorem stepProp_eq_chain_none (st : St) (l : Lit) (prev : List (Nat × Nat)) (v j : Nat)
    (hj : ¬ j = 1) (hp : look prev (j - 1) = none) :
    stepProp st l prev v j = emit st [neg l, (v, true)] := by
  unfold stepProp
  rw [if_neg hj]
  simp [hp]

theorem stepProp_nv (st : St) (l : Lit) (prev : List (Nat × Nat)) (v j : Nat) :
    (stepProp st l prev v j).nv = st.nv := by
  by_cases hj : j = 1
  · rw [stepProp_eq_one st l prev v j hj]; simp [emit]
  · cases h : look prev (j - 1) with
    | none => rw [stepProp_eq_chain_none st l prev v j hj h]; simp [emit]
    | some p => rw [stepProp_eq_chain st l prev v j p hj h]; simp [emit]

theorem stepProp_md (st : St) (l : Lit) (prev : List (Nat × Nat)) (v j : Nat) :
    ∀ w, (stepProp st l prev v j).md w = st.md w := by
  intro w
  by_cases hj : j = 1
  · rw [stepProp_eq_one st l prev v j hj]; simp [emit]
  · cases h : look prev (j - 1) with
    | none => rw [stepProp_eq_chain_none st l prev v j hj h]; simp [emit]
    | some p => rw [stepProp_eq_chain st l prev v j p hj h]; simp [emit]

theorem stepConflict_ok (st : St) (prev : List (Nat × Nat)) (v s sp j : Nat)
    (hsp : sp ≤ s) (hinv : InvB st) (hcl : ClauseLe st)
    (hv : st.md v = decide (j ≤ s)) (hvle : v ≤ st.nv)
    (hprec : RowPrec prev st sp) (hvar : VarOk prev st) :
    InvB (stepConflict st prev v j) ∧ ClauseLe (stepConflict st prev v j) := by
  cases h : look prev j with
  | none =>
    simp only [stepConflict, h]
    exact ⟨hinv, hcl⟩
  | some p =>
    simp only [stepConflict, h]
    have hmem : (j, p) ∈ prev := look_mem h
    have hpcl : holdsB st.md [(p, false), (v, true)] = true := by
      refine row_cover_clause st p v j s hv ?_
      intro htrue
      exact Nat.le_trans (rowPrec_entryLe hprec j p hmem htrue) hsp
    refine ⟨invB_emit st _ hinv hpcl, clauseLe_emit st _ hcl ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1]; exact hvar j p hmem
    · rcases List.mem_cons.mp h1 with h2 | h2
      · rw [h2]; exact hvle
      · exact absurd h2 (by simp)

/-- The two propagation clauses of one row entry, together.  Above `j = 1` the `none` branch
of `stepProp` cannot occur: `Covered prev 1 Kp` and `j ≤ Kp + 1` leave `j - 1` inside the
previous row, so the chained clause is always the one emitted. -/
theorem stepProp_ok (st : St) (l : Lit) (prev : List (Nat × Nat)) (v s sp Kp j : Nat)
    (hsp : sp ≤ s) (hlt : litTrue st.md l = true → sp < s)
    (hinv : InvB st) (hcl : ClauseLe st)
    (hv : st.md v = decide (j ≤ s)) (hvle : v ≤ st.nv) (hlv : l.1 ≤ st.nv)
    (hprec : RowPrec prev st sp) (hvar : VarOk prev st)
    (hlev : Covered prev 1 Kp) (hj : 1 ≤ j) (hjKp : j ≤ Kp + 1) :
    InvB (stepProp st l prev v j) ∧ ClauseLe (stepProp st l prev v j) := by
  by_cases hj1 : j = 1
  · rw [stepProp_eq_one st l prev v j hj1]
    have hclause : holdsB st.md [neg l, (v, true)] = true := by
      refine row_self_clause st l v j s hv ?_
      intro ht
      rw [hj1]
      have := hlt ht
      omega
    refine ⟨invB_emit st _ hinv hclause, clauseLe_emit st _ hcl ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1]; exact hlv
    · rcases List.mem_cons.mp h1 with h2 | h2
      · rw [h2]; exact hvle
      · exact absurd h2 (by simp)
  · cases h : look prev (j - 1) with
    | none =>
      rw [stepProp_eq_chain_none st l prev v j hj1 h]
      exfalso
      have hj2 : 2 ≤ j := by omega
      obtain ⟨w, hw⟩ := hlev (j - 1) (by omega) (by omega)
      obtain ⟨u, hu⟩ := look_of_mem hw
      rw [h] at hu
      exact absurd hu (by simp)
    | some p =>
      rw [stepProp_eq_chain st l prev v j p hj1 h]
      have hmem : (j - 1, p) ∈ prev := look_mem h
      have hpv : st.md p = decide (j - 1 ≤ sp) := hprec (j - 1) p hmem
      have hj2 : 2 ≤ j := by omega
      have hclause : holdsB st.md [neg l, (p, false), (v, true)] = true :=
        row_chain_clause st l p v j s sp hv hpv hsp hlt hj2
      refine ⟨invB_emit st _ hinv hclause, clauseLe_emit st _ hcl ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with h1 | h1
      · rw [h1]; exact hlv
      · rcases List.mem_cons.mp h1 with h2 | h2
        · rw [h2]; exact hvar (j - 1) p hmem
        · rcases List.mem_cons.mp h2 with h3 | h3
          · rw [h3]; exact hvle
          · exact absurd h3 (by simp)

/-! ### One step, allocating `q[i,j]` and emitting its three clauses -/
/-- The state after allocating the counter entry `q[i,j]`. -/
def alloc (st : St) (j s : Nat) : St :=
  { st with nv := st.nv + 1, md := upd st.md (st.nv + 1) (decide (j ≤ s)) }

theorem alloc_nv (st : St) (j s : Nat) : (alloc st j s).nv = st.nv + 1 := rfl

theorem alloc_md_self (st : St) (j s : Nat) : (alloc st j s).md (st.nv + 1) = decide (j ≤ s) :=
  upd_self st.md (st.nv + 1) _

theorem alloc_md_le (st : St) (j s : Nat) : ∀ w, w ≤ st.nv → (alloc st j s).md w = st.md w := by
  intro w hw
  exact upd_ne st.md (by omega) _

theorem rowStep_eq (st : St) (l : Lit) (prev : List (Nat × Nat)) (s j : Nat) :
    rowStep st l prev s j =
      (st.nv + 1, stepProp (stepConflict (alloc st j s) prev (st.nv + 1) j) l prev
        (st.nv + 1) j) := rfl

theorem rowStep_val (st : St) (l : Lit) (prev : List (Nat × Nat)) (s j : Nat) :
    (rowStep st l prev s j).1 = st.nv + 1 := rfl

theorem rowStep_nv (st : St) (l : Lit) (prev : List (Nat × Nat)) (s j : Nat) :
    (rowStep st l prev s j).2.nv = st.nv + 1 := by
  rw [rowStep_eq, stepProp_nv, stepConflict_nv]
  exact alloc_nv st j s

theorem rowStep_md_le (st : St) (l : Lit) (prev : List (Nat × Nat)) (s j : Nat) :
    ∀ w, w ≤ st.nv → (rowStep st l prev s j).2.md w = st.md w := by
  intro w hw
  rw [rowStep_eq, stepProp_md, stepConflict_md]
  exact alloc_md_le st j s w hw

theorem rowStep_md_self (st : St) (l : Lit) (prev : List (Nat × Nat)) (s j : Nat) :
    (rowStep st l prev s j).2.md (st.nv + 1) = decide (j ≤ s) := by
  rw [rowStep_eq, stepProp_md, stepConflict_md]
  exact alloc_md_self st j s

theorem rowStep_inv (st : St) (l : Lit) (prev : List (Nat × Nat)) (s sp Kp j : Nat)
    (hsp : sp ≤ s) (hlt : litTrue st.md l = true → sp < s)
    (hinv : InvB st) (hcl : ClauseLe st) (hl : l.1 ≤ st.nv)
    (hprec : RowPrec prev st sp) (hvar : VarOk prev st)
    (hlev : Covered prev 1 Kp) (hj : 1 ≤ j) (hjKp : j ≤ Kp + 1) :
    InvB (rowStep st l prev s j).2 ∧ ClauseLe (rowStep st l prev s j).2 := by
  rw [rowStep_eq]
  have hinv0 : InvB (alloc st j s) := invB_upd st (st.nv + 1) _ (by omega) hcl hinv
  have hcl0 : ClauseLe (alloc st j s) := clauseLe_upd st (st.nv + 1) _ (by omega) hcl
  have hprec0 : RowPrec prev (alloc st j s) sp := by
    intro a b hab
    rw [alloc_md_le st j s b (by have := hvar a b hab; omega)]
    exact hprec a b hab
  have hlt0 : litTrue (alloc st j s).md l = true → sp < s := by
    intro ht
    apply hlt
    unfold litTrue at ht ⊢
    rwa [alloc_md_le st j s l.1 hl] at ht
  have hvar0 : VarOk prev (alloc st j s) := varOk_mono hvar (by rw [alloc_nv]; omega)
  obtain ⟨hinv1, hcl1⟩ := stepConflict_ok (alloc st j s) prev (st.nv + 1) s sp j
    hsp hinv0 hcl0 (alloc_md_self st j s) (by rw [alloc_nv]; omega) hprec0 hvar0
  have hlt1 : litTrue (stepConflict (alloc st j s) prev (st.nv + 1) j).md l = true → sp < s := by
    intro ht
    apply hlt0
    unfold litTrue at ht ⊢
    rwa [stepConflict_md (alloc st j s) prev (st.nv + 1) j l.1] at ht
  have hprec1 : RowPrec prev (stepConflict (alloc st j s) prev (st.nv + 1) j) sp := by
    intro a b hab
    rw [stepConflict_md (alloc st j s) prev (st.nv + 1) j b]
    exact hprec0 a b hab
  have hvar1 : VarOk prev (stepConflict (alloc st j s) prev (st.nv + 1) j) :=
    varOk_mono hvar (by rw [stepConflict_nv, alloc_nv]; omega)
  have hnv1 : (stepConflict (alloc st j s) prev (st.nv + 1) j).nv = st.nv + 1 := by
    rw [stepConflict_nv]; exact alloc_nv st j s
  exact stepProp_ok (stepConflict (alloc st j s) prev (st.nv + 1) j) l prev (st.nv + 1)
    s sp Kp j hsp hlt1 hinv1 hcl1
    (by rw [stepConflict_md]; exact alloc_md_self st j s)
    (by rw [hnv1]; omega) (by rw [hnv1]; omega) hprec1 hvar1 hlev hj hjKp


theorem rowFrom_nv_ge (l : Lit) (prev : List (Nat × Nat)) (s : Nat) :
    ∀ (fuel : Nat) (st : St) (K : Nat), st.nv ≤ (rowFrom st l prev s fuel K).2.nv := by
  intro fuel
  induction fuel with
  | zero => intro st K; exact Nat.le_refl _
  | succ f ih =>
    intro st K
    dsimp only [rowFrom]
    have h1 : st.nv ≤ (rowStep st l prev s (K - f)).2.nv := by
      rw [rowStep_nv]; omega
    exact Nat.le_trans h1 (ih (rowStep st l prev s (K - f)).2 K)

theorem rowFrom_md_le (l : Lit) (prev : List (Nat × Nat)) (s : Nat) :
    ∀ (fuel : Nat) (st : St) (K w : Nat), w ≤ st.nv →
      (rowFrom st l prev s fuel K).2.md w = st.md w := by
  intro fuel
  induction fuel with
  | zero => intro st K w hw; rfl
  | succ f ih =>
    intro st K w hw
    dsimp only [rowFrom]
    have h1 : w ≤ (rowStep st l prev s (K - f)).2.nv := by
      rw [rowStep_nv]; omega
    rw [ih (rowStep st l prev s (K - f)).2 K w h1]
    exact rowStep_md_le st l prev s (K - f) w hw

theorem covered_cons {e : List (Nat × Nat)} {v lo hi : Nat} (h : Covered e (lo + 1) hi) :
    Covered ((lo, v) :: e) lo hi := by
  intro j h1 h2
  by_cases hj : j = lo
  · subst hj; exact ⟨v, List.mem_cons_self ..⟩
  · obtain ⟨w, hw⟩ := h j (by omega) h2
    exact ⟨w, List.mem_cons_of_mem _ hw⟩

theorem rowFrom_ok (l : Lit) (prev : List (Nat × Nat)) (s sp Kp : Nat) (hsp : sp ≤ s) :
    ∀ (fuel : Nat) (st : St) (K : Nat), fuel ≤ K → K ≤ Kp + 1 →
    (litTrue st.md l = true → sp < s) → InvB st → ClauseLe st → l.1 ≤ st.nv →
    RowPrec prev st sp → Covered prev 1 Kp → VarOk prev st →
      InvB (rowFrom st l prev s fuel K).2 ∧
      ClauseLe (rowFrom st l prev s fuel K).2 ∧
      RowPrec (rowFrom st l prev s fuel K).1 (rowFrom st l prev s fuel K).2 s ∧
      Covered (rowFrom st l prev s fuel K).1 (K - fuel + 1) K ∧
      VarOk (rowFrom st l prev s fuel K).1 (rowFrom st l prev s fuel K).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st K _ _ hlt hinv hcl hl hprec hlev hvar
    refine ⟨hinv, hcl, ?_, ?_, ?_⟩
    · intro a b hab; exact absurd hab (by simp [rowFrom])
    · intro a h1 h2
      have := Nat.le_trans h1 h2
      omega
    · intro a b hab; exact absurd hab (by simp [rowFrom])
  | succ f ih =>
    intro st K hle hK hlt hinv hcl hl hprec hlev hvar
    dsimp only [rowFrom]
    obtain ⟨hinv0, hcl0⟩ := rowStep_inv st l prev s sp Kp (K - f) hsp hlt hinv hcl hl
      hprec hvar hlev (by omega) (by omega)
    have hnv : (rowStep st l prev s (K - f)).2.nv = st.nv + 1 := rowStep_nv st l prev s (K - f)
    have hval : (rowStep st l prev s (K - f)).1 = st.nv + 1 := rowStep_val st l prev s (K - f)
    have hlt' : litTrue (rowStep st l prev s (K - f)).2.md l = true → sp < s := by
      intro ht
      apply hlt
      unfold litTrue at ht ⊢
      rwa [rowStep_md_le st l prev s (K - f) l.1 hl] at ht
    have hprec' : RowPrec prev (rowStep st l prev s (K - f)).2 sp := by
      intro a b hab
      rw [rowStep_md_le st l prev s (K - f) b (by have := hvar a b hab; omega)]
      exact hprec a b hab
    have hvar' : VarOk prev (rowStep st l prev s (K - f)).2 :=
      varOk_mono hvar (by rw [hnv]; omega)
    have hl' : l.1 ≤ (rowStep st l prev s (K - f)).2.nv := by rw [hnv]; omega
    obtain ⟨hinvR, hclR, hprecR, hcovR, hvarR⟩ :=
      ih (rowStep st l prev s (K - f)).2 K (by omega) hK hlt' hinv0 hcl0 hl' hprec' hlev hvar'
    refine ⟨hinvR, hclR, ?_, ?_, ?_⟩
    · intro a b hab
      rcases List.mem_cons.mp hab with h | h
      · have ha : a = K - f := congrArg Prod.fst h
        have hb : b = (rowStep st l prev s (K - f)).1 := congrArg Prod.snd h
        rw [ha, hb, hval]
        rw [rowFrom_md_le l prev s f (rowStep st l prev s (K - f)).2 K (st.nv + 1)
          (by rw [hnv]; omega)]
        exact rowStep_md_self st l prev s (K - f)
      · exact hprecR a b h
    · intro a h1 h2
      have h1' : K - f ≤ a := by omega
      by_cases ha : a = K - f
      · subst ha
        exact ⟨(rowStep st l prev s (K - f)).1, List.mem_cons_self ..⟩
      · obtain ⟨w, hw⟩ := hcovR a (by omega) h2
        exact ⟨w, List.mem_cons_of_mem _ hw⟩
    · intro a b hab
      rcases List.mem_cons.mp hab with h | h
      · have hb : b = (rowStep st l prev s (K - f)).1 := congrArg Prod.snd h
        rw [hb, hval]
        have := rowFrom_nv_ge l prev s f (rowStep st l prev s (K - f)).2 K
        omega
      · exact hvarR a b h

theorem row_ok (st : St) (l : Lit) (K : Nat) (prev : List (Nat × Nat)) (s sp Kp : Nat)
    (hsp : sp ≤ s) (hlt : litTrue st.md l = true → sp < s)
    (hinv : InvB st) (hcl : ClauseLe st) (hl : l.1 ≤ st.nv)
    (hprec : RowPrec prev st sp) (hlev : Covered prev 1 Kp) (hvar : VarOk prev st)
    (hK : K ≤ Kp + 1) :
    InvB (row st l K prev s).2 ∧
    ClauseLe (row st l K prev s).2 ∧
    RowPrec (row st l K prev s).1 (row st l K prev s).2 s ∧
    Covered (row st l K prev s).1 1 K ∧
    VarOk (row st l K prev s).1 (row st l K prev s).2 := by
  have hr : row st l K prev s = rowFrom st l prev s K K := rfl
  rw [hr]
  obtain ⟨a, b, c, d, e⟩ := rowFrom_ok l prev s sp Kp hsp K st K (by omega) hK hlt hinv hcl hl
    hprec hlev hvar
  have hKr : K - K + 1 = 1 := by omega
  rw [hKr] at d
  exact ⟨a, b, c, d, e⟩

/-! ### Counting one literal at a time

`countTrue` is additive over `++`, and a single literal contributes `1` or `0`.  Both are
needed to turn "at most `cap` of the whole list hold" into "the count of the prefix plus the
new literal is still at most `cap`", which is exactly the hypothesis the over-limit clause
`¬l ∨ ¬q[prev,cap]` needs. -/

theorem countTrue_append (p : Nat → Bool) (a b : List Lit) :
    countTrue p (a ++ b) = countTrue p a + countTrue p b := by
  unfold countTrue
  rw [List.filter_append, List.length_append]

theorem countTrue_cons (p : Nat → Bool) (x : Lit) (xs : List Lit) :
    countTrue p (x :: xs) = countTrue p [x] + countTrue p xs := by
  have h : x :: xs = [x] ++ xs := rfl
  rw [h, countTrue_append]

theorem countTrue_single (p : Nat → Bool) (x : Lit) :
    countTrue p [x] = if litTrue p x then 1 else 0 := by
  unfold countTrue
  cases h : litTrue p x <;> simp [h]

theorem countTrue_le_append_left (p : Nat → Bool) (a b : List Lit) :
    countTrue p a ≤ countTrue p (a ++ b) := by
  rw [countTrue_append]; omega

theorem holdsB_single (p : Nat → Bool) (l : Lit) : holdsB p [l] = litTrue p l := by
  simp [holdsB, litTrue]

theorem litTrue_neg_of_false {p : Nat → Bool} {l : Lit} (h : litTrue p l = false) :
    litTrue p (neg l) = true := by
  rw [litTrue_neg, h]
  rfl

/-! ### At most `cap` of a literal list

The counter walks the literals and, after each one, starts a fresh row against the row of the
previous literal.  `s` is the number of literals seen so far that hold, and `RowPrec prev st s`
is the statement that the previous row's entries mean exactly "at least `j` of them hold".

Two counting facts come in from the outside and are never derived here: `s` never exceeds
`cap` (because `s` *is* the count of the prefix and the whole list is within `cap`), and that
is what makes the over-limit clause `¬l ∨ ¬q[prev,cap]` true. -/

/-- The over-limit clause is true: once the prefix already holds `cap` of them, no further
literal can hold. -/
theorem stepCap_inv (st : St) (l : Lit) (prev : List (Nat × Nat)) (cap : Nat) (_s : Nat)
    (hinv : InvB st)
    (hclause : ∀ p0, (cap, p0) ∈ prev → holdsB st.md [neg l, (p0, false)] = true) :
    InvB (stepCap st l prev cap) := by
  cases h : look prev cap with
  | none => simp only [stepCap, h]; exact hinv
  | some p0 => simp only [stepCap, h]; exact invB_emit st _ hinv (hclause p0 (look_mem h))

theorem stepCap_cl (st : St) (l : Lit) (prev : List (Nat × Nat)) (cap : Nat)
    (hcl : ClauseLe st) (hl : l.1 ≤ st.nv) (hvar : VarOk prev st) :
    ClauseLe (stepCap st l prev cap) := by
  cases h : look prev cap with
  | none => simp only [stepCap, h]; exact hcl
  | some p0 =>
    simp only [stepCap, h]
    refine clauseLe_emit st _ hcl ?_
    intro x hx
    rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1]; exact hl
    · rcases List.mem_cons.mp h1 with h2 | h2
      · rw [h2]; exact hvar cap p0 (look_mem h)
      · exact absurd h2 (by simp)

theorem stepCap_nv (st : St) (l : Lit) (prev : List (Nat × Nat)) (cap : Nat) :
    (stepCap st l prev cap).nv = st.nv := by
  cases h : look prev cap with
  | none => simp only [stepCap, h]
  | some p0 => simp only [stepCap, h, emit]

theorem stepCap_md (st : St) (l : Lit) (prev : List (Nat × Nat)) (cap : Nat) :
    ∀ w, (stepCap st l prev cap).md w = st.md w := by
  intro w
  cases h : look prev cap with
  | none => simp only [stepCap, h]
  | some p0 => simp only [stepCap, h, emit]

theorem nextCount_ge (st : St) (l : Lit) (s : Nat) : s ≤ nextCount st l s :=
  Nat.le_add_right s _

theorem nextCount_strict (st : St) (l : Lit) (s : Nat) (h : litTrue st.md l = true) :
    s < nextCount st l s := by
  have h1 : (st.md l.1 == l.2) = true := h
  have h2 : nextCount st l s = s + 1 := by
    unfold nextCount
    rw [h1]
    simp
  rw [h2]
  exact Nat.lt_succ_self s

theorem stepRow_nv (st : St) (l : Lit) (prev : List (Nat × Nat)) (cap i s : Nat) :
    st.nv ≤ (stepRow st l prev cap i s).2.nv := by
  unfold stepRow
  have h1 : st.nv ≤ (rowFrom (stepCap st l prev cap) l prev (nextCount st l s)
      (min i cap) (min i cap)).2.nv := by
    rw [← stepCap_nv st l prev cap]
    exact rowFrom_nv_ge l prev (nextCount st l s) (min i cap) (stepCap st l prev cap) (min i cap)
  rw [show row (stepCap st l prev cap) l (min i cap) prev (nextCount st l s)
      = rowFrom (stepCap st l prev cap) l prev (nextCount st l s) (min i cap) (min i cap)
      from rfl]
  exact h1

theorem stepRow_md (st : St) (l : Lit) (prev : List (Nat × Nat)) (cap i s : Nat) :
    ∀ w, w ≤ st.nv → (stepRow st l prev cap i s).2.md w = st.md w := by
  intro w hw
  unfold stepRow
  have h1 : ∀ w, w ≤ (stepCap st l prev cap).nv →
      (rowFrom (stepCap st l prev cap) l prev (nextCount st l s) (min i cap) (min i cap)).2.md w
        = (stepCap st l prev cap).md w :=
    rowFrom_md_le l prev (nextCount st l s) (min i cap) (stepCap st l prev cap) (min i cap)
  rw [show row (stepCap st l prev cap) l (min i cap) prev (nextCount st l s)
      = rowFrom (stepCap st l prev cap) l prev (nextCount st l s) (min i cap) (min i cap)
      from rfl]
  rw [h1 w (by rw [stepCap_nv]; exact hw)]
  exact stepCap_md st l prev cap w

theorem atMostGo_ok (p : Nat → Bool) (N cap : Nat) (allLits : List Lit)
    (hlen : ∀ l ∈ allLits, l.1 ≤ N) :
    ∀ (lits : List Lit) (pre : List Lit) (st : St) (i : Nat)
      (prev : List (Nat × Nat)) (s : Nat),
      allLits = pre ++ lits →
      countTrue st.md pre = s →
      (∀ w, w ≤ N → st.md w = p w) →
      N ≤ st.nv →
      InvB st → ClauseLe st →
      RowPrec prev st s → Covered prev 1 (min (i - 1) cap) → VarOk prev st →
      countTrue p allLits ≤ cap →
      InvB (atMostGo st lits cap i prev s) ∧ ClauseLe (atMostGo st lits cap i prev s) := by
  intro lits
  induction lits with
  | nil =>
    intro pre st i prev s heq hcount hagree hN hinv hcl hprec hcov hvar hcap
    simp only [atMostGo]
    exact ⟨hinv, hcl⟩
  | cons l rest ih =>
    intro pre st i prev s heq hcount hagree hN hinv hcl hprec hcov hvar hcap
    -- every literal involved is below `N`, hence below `st.nv` and reads the same as under `p`
    have hmemA : ∀ x ∈ pre ++ [l], x ∈ allLits := by
      intro x hx
      rw [heq, ← List.singleton_append, ← List.append_assoc]
      exact List.mem_append_left _ hx
    have hpreN : ∀ x ∈ pre ++ [l], x.1 ≤ N := fun x hx => hlen x (hmemA x hx)
    have hltN : l.1 ≤ N := hpreN l (List.mem_append_right _ (List.mem_singleton_self l))
    have hlv1 : l.1 ≤ st.nv := Nat.le_trans hltN hN
    have hcountP : countTrue p pre = s := by
      rw [← hcount]
      exact countTrue_congr (fun x hx => (hagree x.1 (hlen x (by
        rw [heq]; exact List.mem_append_left _ hx))).symm)
    -- the over-limit clause: a prefix already holding `cap` leaves no room for `l`
    have hnotl : cap ≤ s → litTrue st.md l = false := by
      intro hcs
      have hsum : countTrue p allLits = s + countTrue p [l] + countTrue p rest := by
        rw [heq, countTrue_append, countTrue_cons, hcountP]
        omega
      have hzero : countTrue p [l] + countTrue p rest = 0 := by omega
      have hl0 : countTrue p [l] = 0 := by omega
      have hz : (if litTrue p l then 1 else 0) = 0 := by
        rw [← countTrue_single p l]; exact hl0
      have hp_false : litTrue p l = false := by
        by_cases ht : litTrue p l = true
        · rw [ht] at hz; simp at hz
        · simpa using ht
      rw [show litTrue st.md l = litTrue p l from by
        unfold litTrue; rw [hagree l.1 hltN]]
      exact hp_false
    have hclause : ∀ p0, (cap, p0) ∈ prev → holdsB st.md [neg l, (p0, false)] = true := by
      intro p0 hp0
      have hpv : st.md p0 = decide (cap ≤ s) := hprec cap p0 hp0
      unfold holdsB
      by_cases hT : st.md p0 = true
      · have hcs : cap ≤ s := by rw [hpv, decide_eq_true_iff] at hT; exact hT
        exact List.any_eq_true.mpr
          ⟨neg l, List.mem_cons_self .., litTrue_neg_of_false (hnotl hcs)⟩
      · exact List.any_eq_true.mpr
          ⟨(p0, false), List.mem_cons_of_mem _ (List.mem_cons_self ..), by simpa using hT⟩
    have hminK : min i cap ≤ min (i - 1) cap + 1 := by
      by_cases hc : cap ≤ i - 1
      · have h1 : min (i - 1) cap = cap := Nat.min_eq_right hc
        have h2 : min i cap = cap := Nat.min_eq_right (by omega)
        omega
      · have h1 : min (i - 1) cap = i - 1 := Nat.min_eq_left (by omega)
        have h2 : min i cap ≤ i := Nat.min_le_left ..
        omega
    cases rest with
    | nil =>
      rw [atMostGo_cons_nil]
      exact ⟨stepCap_inv st l prev cap s hinv hclause,
        stepCap_cl st l prev cap hcl hlv1 hvar⟩
    | cons r rs =>
      rw [atMostGo_cons_cons]
      have hnv1 : (stepCap st l prev cap).nv = st.nv := stepCap_nv st l prev cap
      have hmd1 : ∀ w, (stepCap st l prev cap).md w = st.md w := stepCap_md st l prev cap
      have hinv1 : InvB (stepCap st l prev cap) := stepCap_inv st l prev cap s hinv hclause
      have hcl1 : ClauseLe (stepCap st l prev cap) := stepCap_cl st l prev cap hcl hlv1 hvar
      have hl1 : l.1 ≤ (stepCap st l prev cap).nv := by rw [hnv1]; exact hlv1
      have hlt1 : litTrue (stepCap st l prev cap).md l = true →
          s < nextCount st l s := by
        intro ht
        apply nextCount_strict st l s
        unfold litTrue at ht ⊢
        rwa [hmd1 l.1] at ht
      have hprec1 : RowPrec prev (stepCap st l prev cap) s := by
        intro a b hab
        rw [hmd1 b]
        exact hprec a b hab
      have hvar1 : VarOk prev (stepCap st l prev cap) := varOk_mono hvar (by rw [hnv1]; omega)
      obtain ⟨hinv2, hcl2, hprec2, hcov2, hvar2⟩ :=
        row_ok (stepCap st l prev cap) l (min i cap) prev (nextCount st l s) s
          (min (i - 1) cap) (nextCount_ge st l s) hlt1 hinv1 hcl1 hl1 hprec1 hcov hvar1 hminK
      refine ih (pre ++ [l]) (stepRow st l prev cap i s).2 (i + 1)
        (stepRow st l prev cap i s).1 (nextCount st l s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcap
      · rw [heq, ← List.singleton_append, ← List.append_assoc]
      · -- the new count is the count of the extended prefix
        unfold nextCount
        have e1 : countTrue (stepRow st l prev cap i s).2.md (pre ++ [l])
            = countTrue (stepCap st l prev cap).md (pre ++ [l]) :=
          countTrue_congr (fun x hx =>
            (stepRow_md st l prev cap i s x.1 (by
              have := hpreN x hx; rw [← hnv1]; omega)).trans (hmd1 x.1).symm)
        rw [e1]
        have e2 : countTrue (stepCap st l prev cap).md (pre ++ [l])
            = countTrue st.md (pre ++ [l]) :=
          countTrue_congr (fun x hx => hmd1 x.1)
        rw [e2, countTrue_append, countTrue_single, hcount]
        rw [show litTrue st.md l = (st.md l.1 == l.2) from rfl]
      · -- the assignment below `N` is still `p`
        intro w hw
        rw [stepRow_md st l prev cap i s w (by omega)]
        exact hagree w hw
      · -- the count of allocated variables only grows
        exact Nat.le_trans hN (stepRow_nv st l prev cap i s)
      · exact hinv2
      · exact hcl2
      · exact hprec2
      · exact hcov2
      · exact hvar2

/-! ### What every constraint step preserves

A constraint never falsifies an earlier clause, never mentions an unallocated variable, never
rewrites the assignment below the starting variable count, and never decreases that count.
Packaging the four together means `groupStep` can walk its eight constraints without
restating them, and the final `caseBuildWith` reads the whole model off the last state. -/

def StepOk (st st' : St) (N : Nat) : Prop :=
  InvB st' ∧ ClauseLe st' ∧ (∀ w, w ≤ N → st'.md w = st.md w) ∧ st.nv ≤ st'.nv

theorem StepOk.trans {st st' st'' : St} {N : Nat}
    (h1 : StepOk st st' N) (h2 : StepOk st' st'' N) : StepOk st st'' N := by
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  exact ⟨a2, b2, fun w hw => (c2 w hw).trans (c1 w hw), Nat.le_trans d1 d2⟩

theorem atMostGo_md_le (cap : Nat) :
    ∀ (lits : List Lit) (st : St) (i : Nat) (prev : List (Nat × Nat)) (s w : Nat),
      w ≤ st.nv → (atMostGo st lits cap i prev s).md w = st.md w := by
  intro lits
  induction lits with
  | nil => intro st i prev s w hw; simp only [atMostGo]
  | cons l rest ih =>
    intro st i prev s w hw
    cases rest with
    | nil => rw [atMostGo_cons_nil]; exact stepCap_md st l prev cap w
    | cons r rs =>
      rw [atMostGo_cons_cons]
      have h1 : w ≤ (stepRow st l prev cap i s).2.nv :=
        Nat.le_trans hw (stepRow_nv st l prev cap i s)
      rw [ih (stepRow st l prev cap i s).2 (i + 1) _ (nextCount st l s) w h1]
      exact stepRow_md st l prev cap i s w hw

theorem atMostGo_nv_ge (cap : Nat) :
    ∀ (lits : List Lit) (st : St) (i : Nat) (prev : List (Nat × Nat)) (s : Nat),
      st.nv ≤ (atMostGo st lits cap i prev s).nv := by
  intro lits
  induction lits with
  | nil => intro st i prev s; exact Nat.le_refl _
  | cons l rest ih =>
    intro st i prev s
    cases rest with
    | nil => rw [atMostGo_cons_nil]; exact Nat.le_of_eq (stepCap_nv st l prev cap).symm
    | cons r rs =>
      rw [atMostGo_cons_cons]
      exact Nat.le_trans (stepRow_nv st l prev cap i s)
        (ih (stepRow st l prev cap i s).2 (i + 1) _ (nextCount st l s))

/-! ### The `cap = 0` branch: one unit clause per literal -/

theorem foldNeg_step (lits : List Lit) :
    ∀ (st : St) (N : Nat),
      (∀ l ∈ lits, litTrue st.md l = false) →
      (∀ l ∈ lits, l.1 ≤ st.nv) →
      InvB st → ClauseLe st →
      StepOk st (lits.foldl (fun s l => emit s [neg l]) st) N := by
  induction lits with
  | nil => intro st N hall hlv hinv hcl; exact ⟨hinv, hcl, fun w _ => rfl, Nat.le_refl _⟩
  | cons l rest ih =>
    intro st N hall hlv hinv hcl
    have hcons : ∀ x ∈ rest, litTrue st.md x = false := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    have hlv' : ∀ x ∈ rest, x.1 ≤ st.nv := fun x hx => hlv x (List.mem_cons_of_mem _ hx)
    have hnotl : litTrue st.md l = false := hall l (List.mem_cons_self ..)
    have hclause : holdsB st.md [neg l] = true := by
      rw [holdsB_single]
      exact litTrue_neg_of_false hnotl
    have hinv1 : InvB (emit st [neg l]) := invB_emit st _ hinv hclause
    have hcl1 : ClauseLe (emit st [neg l]) := by
      refine clauseLe_emit st _ hcl ?_
      intro x hx
      rw [show x = neg l from by simpa using hx]
      exact hlv l (List.mem_cons_self ..)
    obtain ⟨a, b, c, d⟩ := ih (emit st [neg l]) N
      (fun x hx => by
        rw [show (emit st [neg l]).md = st.md from rfl]
        exact hcons x hx)
      (fun x hx => by
        rw [show (emit st [neg l]).nv = st.nv from rfl]
        exact hlv' x hx)
      hinv1 hcl1
    exact ⟨a, b, fun w hw => (c w hw).trans (by rw [show (emit st [neg l]).md = st.md from rfl]),
      Nat.le_trans (Nat.le_of_eq (by rw [show (emit st [neg l]).nv = st.nv from rfl])) d⟩

/-! ### `atMost`, the three branches -/

theorem atMost_step (p : Nat → Bool) (N cap : Nat) (lits : List Lit) (st : St)
    (hlen : ∀ l ∈ lits, l.1 ≤ N)
    (hagree : ∀ w, w ≤ N → st.md w = p w)
    (hN : N ≤ st.nv) (hinv : InvB st) (hcl : ClauseLe st)
    (hcap : countTrue p lits ≤ cap) :
    StepOk st (atMost st lits cap) N := by
  by_cases h1 : cap ≥ lits.length
  · rw [show atMost st lits cap = st from by unfold atMost; rw [if_pos h1]]
    exact ⟨hinv, hcl, fun w _ => rfl, Nat.le_refl _⟩
  · by_cases h2 : cap = 0
    · rw [show atMost st lits cap = lits.foldl (fun s l => emit s [neg l]) st from by
        unfold atMost; rw [if_neg h1, if_pos h2]]
      have hz : countTrue p lits = 0 := by omega
      have hall : ∀ l ∈ lits, litTrue st.md l = false := by
        intro l hl
        have h := countTrue_zero hz l hl
        unfold litTrue at h ⊢
        rw [hagree l.1 (hlen l hl)]
        exact h
      exact foldNeg_step lits st N hall (fun l hl => Nat.le_trans (hlen l hl) hN) hinv hcl
    · rw [show atMost st lits cap = atMostGo st lits cap 1 [] 0 from by
        unfold atMost; rw [if_neg h1, if_neg h2]]
      have hok := atMostGo_ok p N cap lits hlen lits [] st 1 [] 0 rfl
        (show countTrue st.md ([] : List Lit) = 0 from rfl) hagree hN hinv hcl
        (fun j v hv => by simp at hv)
        (fun j h1' h2' => by
          rw [show min (1 - 1) cap = 0 from Nat.min_eq_left (Nat.zero_le cap)] at h2'
          exact absurd h1' (by omega))
        (fun j v hv => by simp at hv) hcap
      obtain ⟨a, b⟩ := hok
      refine ⟨a, b, ?_, ?_⟩
      · intro w hw
        exact atMostGo_md_le cap lits st 1 [] 0 w (Nat.le_trans hw hN)
      · exact atMostGo_nv_ge cap lits st 1 [] 0

theorem upperC_step (p : Nat → Bool) (N : Nat) (terms : List Lit) (bound : Int) (st : St)
    (hb : 0 ≤ bound)
    (hlen : ∀ l ∈ terms, l.1 ≤ N)
    (hagree : ∀ w, w ≤ N → st.md w = p w)
    (hN : N ≤ st.nv) (hinv : InvB st) (hcl : ClauseLe st)
    (hcnt : countTrue p terms ≤ bound.toNat) :
    StepOk st (upperC st terms bound) N := by
  have hnb : ¬ bound < 0 := by omega
  rw [show upperC st terms bound = atMost st terms bound.toNat from by
    unfold upperC; rw [if_neg hnb]]
  exact atMost_step p N bound.toNat terms st hlen hagree hN hinv hcl hcnt

theorem countTrue_le_length (p : Nat → Bool) (l : List Lit) : countTrue p l ≤ l.length := by
  unfold countTrue
  exact List.length_filter_le ..

theorem countTrue_map_neg (p : Nat → Bool) (terms : List Lit) :
    countTrue p (terms.map neg) = terms.length - countTrue p terms := by
  induction terms with
  | nil => rfl
  | cons x xs ih =>
    have hb := countTrue_le_length p xs
    have hL : countTrue p ((x :: xs).map neg)
        = countTrue p [neg x] + countTrue p (xs.map neg) := by
      rw [List.map_cons, countTrue_cons]
    have hR : countTrue p (x :: xs) = countTrue p [x] + countTrue p xs :=
      countTrue_cons p x xs
    rw [hL, hR, ih, countTrue_single p (neg x), countTrue_single p x, litTrue_neg,
      List.length_cons]
    cases h : litTrue p x <;> simp <;> omega

theorem equalC_step (p : Nat → Bool) (N : Nat) (terms : List Lit) (count : Int) (st : St)
    (hb0 : 0 ≤ count) (hb1 : 0 ≤ (terms.length : Int) - count)
    (hlen : ∀ l ∈ terms, l.1 ≤ N)
    (hagree : ∀ w, w ≤ N → st.md w = p w)
    (hN : N ≤ st.nv) (hinv : InvB st) (hcl : ClauseLe st)
    (hcnt : countTrue p terms = count.toNat) :
    StepOk st (equalC st terms count) N := by
  have hcnt1 : countTrue p terms ≤ count.toNat := Nat.le_of_eq hcnt
  have hU1 := upperC_step p N terms count st hb0 hlen hagree hN hinv hcl hcnt1
  have hU1' := hU1
  obtain ⟨a1, b1, c1, d1⟩ := hU1'
  have hN1 : N ≤ (upperC st terms count).nv := Nat.le_trans hN d1
  have hb1' : 0 ≤ (terms.length : Int) - count := hb1
  have hcnt2 : countTrue p (terms.map neg) ≤ ((terms.length : Int) - count).toNat := by
    rw [countTrue_map_neg, hcnt]
    omega
  have h2 := upperC_step p N (terms.map neg) ((terms.length : Int) - count)
    (upperC st terms count) hb1'
    (fun l hl => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
      exact hlen x hx)
    (fun w hw => (c1 w hw).trans (hagree w hw))
    hN1 a1 b1 hcnt2
  exact StepOk.trans hU1 h2

/-! ### One constraint, and the fold over the eight constraints of a vertex -/

/-- What the graph supplies for one constraint: a non-negative bound, a bound no larger than
the number of literals, and the count of literals that actually hold matching it (`equal`) or
staying within it (`upper`).  Nothing here is derivable from the formula; it is the
combinatorics, and it is the only hypothesis `realize` will carry. -/
def Good (p : Nat → Bool) (c : Cons) : Prop :=
  0 ≤ c.2.1 ∧ c.2.1 ≤ (c.1.length : Int) ∧
  (c.2.2 = true → countTrue p c.1 = c.2.1.toNat) ∧
  (c.2.2 = false → countTrue p c.1 ≤ c.2.1.toNat)

theorem applyCons_step (p : Nat → Bool) (N : Nat) (st : St) (c : Cons)
    (hg : Good p c) (hlen : ∀ l ∈ c.1, l.1 ≤ N)
    (hagree : ∀ w, w ≤ N → st.md w = p w) (hN : N ≤ st.nv)
    (hinv : InvB st) (hcl : ClauseLe st) :
    StepOk st (applyCons st c) N := by
  obtain ⟨hb0, hbl, heq, hub⟩ := hg
  have hb1 : 0 ≤ (c.1.length : Int) - c.2.1 := by omega
  by_cases h : c.2.2 = true
  · have hap : applyCons st c = equalC st c.1 c.2.1 := by
      unfold applyCons; rw [if_pos h]
    rw [hap]
    exact equalC_step p N c.1 c.2.1 st hb0 hb1 hlen hagree hN hinv hcl (heq h)
  · have h2 : c.2.2 = false := by
      cases hh : c.2.2 with
      | false => rfl
      | true => exact absurd hh h
    have hap : applyCons st c = upperC st c.1 c.2.1 := by
      unfold applyCons; rw [if_neg h]
    rw [hap]
    exact upperC_step p N c.1 c.2.1 st hb0 hlen hagree hN hinv hcl (hub h2)

theorem foldCons_step (p : Nat → Bool) (N : Nat) :
    ∀ (cs : List Cons) (st : St),
      (∀ c ∈ cs, Good p c) →
      (∀ c ∈ cs, ∀ l ∈ c.1, l.1 ≤ N) →
      (∀ w, w ≤ N → st.md w = p w) → N ≤ st.nv →
      InvB st → ClauseLe st →
      StepOk st (cs.foldl applyCons st) N := by
  intro cs
  induction cs with
  | nil => intro st hg hl ha hN hinv hcl; exact ⟨hinv, hcl, fun w _ => rfl, Nat.le_refl _⟩
  | cons c rest ih =>
    intro st hg hl ha hN hinv hcl
    have h1 := applyCons_step p N st c (hg c (List.mem_cons_self ..))
      (hl c (List.mem_cons_self ..)) ha hN hinv hcl
    have h1' := h1
    obtain ⟨a, b, c1, d1⟩ := h1'
    have h2 := ih (applyCons st c) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (fun w hw => (c1 w hw).trans (ha w hw)) (Nat.le_trans hN d1) a b
    exact StepOk.trans h1 h2

theorem groupStep_step (p : Nat → Bool) (N : Nat) (masks groups : List (List Bool)) (z : Nat)
    (st : St)
    (hg : ∀ c ∈ groupCons masks groups z, Good p c)
    (hl : ∀ c ∈ groupCons masks groups z, ∀ l ∈ c.1, l.1 ≤ N)
    (ha : ∀ w, w ≤ N → st.md w = p w) (hN : N ≤ st.nv)
    (hinv : InvB st) (hcl : ClauseLe st) :
    StepOk st (groupStep masks groups z st) N :=
  foldCons_step p N (groupCons masks groups z) st hg hl ha hN hinv hcl

theorem foldGroup_step (p : Nat → Bool) (N : Nat) (masks groups : List (List Bool)) :
    ∀ (zs : List Nat) (st : St),
      (∀ z ∈ zs, ∀ c ∈ groupCons masks groups z, Good p c) →
      (∀ z ∈ zs, ∀ c ∈ groupCons masks groups z, ∀ l ∈ c.1, l.1 ≤ N) →
      (∀ w, w ≤ N → st.md w = p w) → N ≤ st.nv →
      InvB st → ClauseLe st →
      StepOk st (zs.foldl (fun st z => groupStep masks groups z st) st) N := by
  intro zs
  induction zs with
  | nil => intro st hg hl ha hN hinv hcl; exact ⟨hinv, hcl, fun w _ => rfl, Nat.le_refl _⟩
  | cons z rest ih =>
    intro st hg hl ha hN hinv hcl
    have h1 := groupStep_step p N masks groups z st (hg z (List.mem_cons_self ..))
      (hl z (List.mem_cons_self ..)) ha hN hinv hcl
    have h1' := h1
    obtain ⟨a, b, c1, d1⟩ := h1'
    have h2 := ih (groupStep masks groups z st)
      (fun x hx => hg x (List.mem_cons_of_mem _ hx))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (fun w hw => (c1 w hw).trans (ha w hw)) (Nat.le_trans hN d1) a b
    exact StepOk.trans h1 h2

/-! ### The whole builder -/

/-- Every clause `caseBuildWith` collects is true under the assignment it returns, provided the
graph supplies the counts for every vertex.  This is the formula half of `realize`. -/
theorem caseBuildWith_model (masks groups : List (List Bool)) (p : Nat → Bool) (N : Nat)
    (hN : N = groups.length * (groups.length - 1) / 2)
    (hg : ∀ z ∈ List.range groups.length, ∀ c ∈ groupCons masks groups z, Good p c)
    (hl : ∀ z ∈ List.range groups.length, ∀ c ∈ groupCons masks groups z,
      ∀ l ∈ c.1, l.1 ≤ N) :
    ∀ c ∈ (caseBuildWith masks groups p).2.1,
      holdsB (caseBuildWith masks groups p).2.2 c = true := by
  have hbase : (initSt groups p).nv = N := hN.symm
  have hstep := foldGroup_step p N masks groups (List.range groups.length) (initSt groups p)
    hg hl (fun w _ => rfl) (Nat.le_of_eq hbase.symm)
    (fun c hc => absurd hc (by simp [initSt]))
    (fun c hc => absurd hc (by simp [initSt]))
  obtain ⟨hinv, hcl, ha, hnv⟩ := hstep
  intro c hc
  unfold caseBuildWith at hc ⊢
  exact hinv c (List.mem_reverse.mp hc)

/-! ### The constraint family only names pair variables

Every term of every constraint `groupCons` emits is `pairId n z w` for some other vertex `w`
of the same `n = groups.length` -- the pair equation never mentions an auxiliary variable.
Two consequences are used below: all identifiers are at least one (`pairId` is a successor),
and for the eighteen outside vertices, all of them are below the `153` pair variables the
header allocates. -/

theorem groupCons_terms (masks groups : List (List Bool)) (z : Nat) :
    ∀ c ∈ groupCons masks groups z, ∀ l ∈ c.1,
      ∃ w, w < groups.length ∧ w ≠ z ∧ l = (pairId groups.length z w, true) := by
  intro c hc l hl
  have key : ∀ (ws : List Nat) (l : Lit),
      l ∈ ws.map (fun w => (pairId groups.length z w, true)) →
      (∀ w ∈ ws, w < groups.length) → (∀ w ∈ ws, w ≠ z) →
      ∃ w, w < groups.length ∧ w ≠ z ∧ l = (pairId groups.length z w, true) := by
    intro ws l hl hws hne
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hl
    exact ⟨w, hws w hw, hne w hw, rfl⟩
  simp only [groupCons] at hc
  rcases List.mem_cons.mp hc with h | h
  · rw [h] at hl
    refine key _ l hl ?_ ?_
    · intro w hw
      exact List.mem_range.mp (List.mem_filter.mp hw).1
    · intro w hw
      have := (List.mem_filter.mp hw).2
      simpa using this
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    refine key _ l hl ?_ ?_
    · intro w hw
      exact List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hw).1).1
    · intro w hw
      have := (List.mem_filter.mp (List.mem_filter.mp hw).1).2
      simpa using this

theorem groupCons_terms_pos (masks groups : List (List Bool)) (z : Nat) :
    ∀ c ∈ groupCons masks groups z, ∀ l ∈ c.1, 1 ≤ l.1 := by
  intro c hc l hl
  obtain ⟨w, -, -, rfl⟩ := groupCons_terms masks groups z c hc l hl
  unfold pairId
  exact Nat.le_add_right 1 _

/-- Every pair of the eighteen outside vertices is one of the `153` pair variables. -/
theorem pairId_le_153 : ∀ z w : Fin 18, z ≠ w → pairId 18 (z : Nat) (w : Nat) ≤ 153 := by
  decide

theorem groupCons_terms_le (masks groups : List (List Bool)) (z : Nat)
    (hz : z < 18) (hlen : groups.length = 18) :
    ∀ c ∈ groupCons masks groups z, ∀ l ∈ c.1, l.1 ≤ 153 := by
  intro c hc l hl
  obtain ⟨w, hw, hne, rfl⟩ := groupCons_terms masks groups z c hc l hl
  have hw18 : w < 18 := by rw [← hlen]; exact hw
  have hne' : (⟨z, hz⟩ : Fin 18) ≠ ⟨w, hw18⟩ := by
    intro h
    exact hne ((congrArg Fin.val h).symm)
  have h := pairId_le_153 ⟨z, hz⟩ ⟨w, hw18⟩ hne'
  rw [hlen]
  exact h

/-! ### Reading the model off the builder as `CNF.eval` -/

/-- Reading the model off the builder as `CNF.eval`. -/
theorem eval_of_all {cs : List Clause} {a : Nat → Bool} (h : cs.all (holdsB a) = true) :
    CNF.eval a (⟨(cs.map CNF.Clause.ofLiterals).toArray⟩ : CNF Nat) = true := by
  rw [CNF.eval, ← Array.all_toList]
  simp only [List.toList_toArray, List.all_map, Function.comp_def, clause_eval_eq,
    CNF.Clause.literals_ofLiterals]
  exact h

/-! ### The clause list does not depend on the assignment

`realize` must produce a model for `cellCNF k`, and `cellCNF k` is built with the *empty*
assignment of the pair variables: the archived formula is the same clause list whichever
colouring the graph has, because a counter clause never mentions the count.  The count only
reaches the auxiliary variables' values, through `nextCount`.  So the pair (clauses so far,
variable count) is invariant in `p`, and `SameCN` records exactly that.

This is why the Sinz argument and the formula can be separated at all: the argument is about
*one* assignment, the formula is about *none*. -/

def SameCN (st st' : St) : Prop := st.acc = st'.acc ∧ st.nv = st'.nv

theorem emit_same {st st' : St} (h : SameCN st st') {c c' : Clause} (hc : c = c') :
    SameCN (emit st c) (emit st' c') := by
  obtain ⟨h1, h2⟩ := h
  subst hc
  exact ⟨by simp [emit, h1], by simp [emit, h2]⟩

theorem stepCap_same (l : Lit) (prev : List (Nat × Nat)) (cap : Nat) {st st' : St}
    (h : SameCN st st') : SameCN (stepCap st l prev cap) (stepCap st' l prev cap) := by
  cases hlk : look prev cap with
  | none => simpa only [stepCap, hlk] using h
  | some p => simpa only [stepCap, hlk] using emit_same h rfl

theorem stepConflict_same (prev : List (Nat × Nat)) (v j : Nat) {st st' : St}
    (h : SameCN st st') : SameCN (stepConflict st prev v j) (stepConflict st' prev v j) := by
  cases hlk : look prev j with
  | none => simpa only [stepConflict, hlk] using h
  | some p => simpa only [stepConflict, hlk] using emit_same h rfl

theorem stepProp_same (l : Lit) (prev : List (Nat × Nat)) (v j : Nat) {st st' : St}
    (h : SameCN st st') : SameCN (stepProp st l prev v j) (stepProp st' l prev v j) := by
  by_cases hj : j = 1
  · rw [stepProp_eq_one st l prev v j hj, stepProp_eq_one st' l prev v j hj]
    exact emit_same h rfl
  · cases hlk : look prev (j - 1) with
    | none =>
      rw [stepProp_eq_chain_none st l prev v j hj hlk,
        stepProp_eq_chain_none st' l prev v j hj hlk]
      exact emit_same h rfl
    | some p =>
      rw [stepProp_eq_chain st l prev v j p hj hlk,
        stepProp_eq_chain st' l prev v j p hj hlk]
      exact emit_same h rfl

theorem alloc_same (j s s' : Nat) {st st' : St} (h : SameCN st st') :
    SameCN (alloc st j s) (alloc st' j s') := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by simp [alloc, h1], by simp [alloc, h2]⟩

theorem rowStep_fst_same (l : Lit) (prev : List (Nat × Nat)) (s s' j : Nat) {st st' : St}
    (h : SameCN st st') : (rowStep st l prev s j).1 = (rowStep st' l prev s' j).1 := by
  rw [rowStep_val, rowStep_val, h.2]

theorem rowStep_snd_same (l : Lit) (prev : List (Nat × Nat)) (s s' j : Nat) {st st' : St}
    (h : SameCN st st') : SameCN (rowStep st l prev s j).2 (rowStep st' l prev s' j).2 := by
  obtain ⟨h1, h2⟩ := h
  rw [rowStep_eq, rowStep_eq, ← h2]
  exact stepProp_same l prev (st.nv + 1) j
    (stepConflict_same prev (st.nv + 1) j (alloc_same j s s' ⟨h1, h2⟩))

theorem rowFrom_same (l : Lit) (prev : List (Nat × Nat)) :
    ∀ (fuel K : Nat) (s s' : Nat) (st st' : St), SameCN st st' →
      (rowFrom st l prev s fuel K).1 = (rowFrom st' l prev s' fuel K).1 ∧
      SameCN (rowFrom st l prev s fuel K).2 (rowFrom st' l prev s' fuel K).2 := by
  intro fuel
  induction fuel with
  | zero => intro K s s' st st' h; exact ⟨rfl, h⟩
  | succ f ih =>
    intro K s s' st st' h
    dsimp only [rowFrom]
    obtain ⟨hfirst, hrest⟩ := ih K s s'
      (rowStep st l prev s (K - f)).2 (rowStep st' l prev s' (K - f)).2
      (rowStep_snd_same l prev s s' (K - f) h)
    exact ⟨by rw [rowStep_fst_same l prev s s' (K - f) h, hfirst], hrest⟩

theorem row_same (l : Lit) (K : Nat) (prev : List (Nat × Nat)) (s s' : Nat) {st st' : St}
    (h : SameCN st st') :
    (row st l K prev s).1 = (row st' l K prev s').1 ∧
    SameCN (row st l K prev s).2 (row st' l K prev s').2 :=
  rowFrom_same l prev K K s s' st st' h

theorem stepRow_same (l : Lit) (prev : List (Nat × Nat)) (cap i s s' : Nat) {st st' : St}
    (h : SameCN st st') :
    (stepRow st l prev cap i s).1 = (stepRow st' l prev cap i s').1 ∧
    SameCN (stepRow st l prev cap i s).2 (stepRow st' l prev cap i s').2 :=
  row_same l (min i cap) prev (nextCount st l s) (nextCount st' l s')
    (stepCap_same l prev cap h)

theorem atMostGo_same (cap : Nat) :
    ∀ (lits : List Lit) (st st' : St) (i : Nat) (prev prev' : List (Nat × Nat))
      (s s' : Nat), prev = prev' → SameCN st st' →
      SameCN (atMostGo st lits cap i prev s) (atMostGo st' lits cap i prev' s') := by
  intro lits
  induction lits with
  | nil => intro st st' i prev prev' s s' hp h; simpa only [atMostGo] using h
  | cons l rest ih =>
    intro st st' i prev prev' s s' hp h
    subst hp
    cases rest with
    | nil =>
      rw [atMostGo_cons_nil, atMostGo_cons_nil]
      exact stepCap_same l prev cap h
    | cons r rs =>
      rw [atMostGo_cons_cons, atMostGo_cons_cons]
      exact ih _ _ (i + 1) _ _ _ _
        (stepRow_same l prev cap i s s' h).1 (stepRow_same l prev cap i s s' h).2

theorem foldNeg_same (lits : List Lit) :
    ∀ {st st' : St}, SameCN st st' →
      SameCN (lits.foldl (fun s l => emit s [neg l]) st)
        (lits.foldl (fun s l => emit s [neg l]) st') := by
  induction lits with
  | nil => intro st st' h; exact h
  | cons l rest ih => intro st st' h; exact ih (emit_same h rfl)

theorem atMost_same (cap : Nat) (lits : List Lit) {st st' : St} (h : SameCN st st') :
    SameCN (atMost st lits cap) (atMost st' lits cap) := by
  unfold atMost
  by_cases h1 : cap ≥ lits.length
  · rw [if_pos h1, if_pos h1]; exact h
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : cap = 0
    · rw [if_pos h2, if_pos h2]; exact foldNeg_same lits h
    · rw [if_neg h2, if_neg h2]
      exact atMostGo_same cap lits st st' 1 [] [] 0 0 rfl h

theorem upperC_same (terms : List Lit) (bound : Int) {st st' : St} (h : SameCN st st') :
    SameCN (upperC st terms bound) (upperC st' terms bound) := by
  unfold upperC
  by_cases hb : bound < 0
  · rw [if_pos hb, if_pos hb]; exact emit_same h rfl
  · rw [if_neg hb, if_neg hb]; exact atMost_same bound.toNat terms h

theorem equalC_same (terms : List Lit) (count : Int) {st st' : St} (h : SameCN st st') :
    SameCN (equalC st terms count) (equalC st' terms count) := by
  unfold equalC
  exact upperC_same (terms.map neg) _ (upperC_same terms count h)

theorem applyCons_same (c : Cons) {st st' : St} (h : SameCN st st') :
    SameCN (applyCons st c) (applyCons st' c) := by
  unfold applyCons
  by_cases hb : c.2.2 = true
  · rw [if_pos hb, if_pos hb]; exact equalC_same c.1 c.2.1 h
  · rw [if_neg hb, if_neg hb]; exact upperC_same c.1 c.2.1 h

theorem foldCons_same (cs : List Cons) :
    ∀ {st st' : St}, SameCN st st' →
      SameCN (cs.foldl applyCons st) (cs.foldl applyCons st') := by
  induction cs with
  | nil => intro st st' h; exact h
  | cons c rest ih => intro st st' h; exact ih (applyCons_same c h)

theorem groupStep_same (masks groups : List (List Bool)) (z : Nat) {st st' : St}
    (h : SameCN st st') : SameCN (groupStep masks groups z st) (groupStep masks groups z st') :=
  foldCons_same (groupCons masks groups z) h

theorem foldGroup_same (masks groups : List (List Bool)) (zs : List Nat) :
    ∀ {st st' : St}, SameCN st st' →
      SameCN (zs.foldl (fun st z => groupStep masks groups z st) st)
        (zs.foldl (fun st z => groupStep masks groups z st) st') := by
  induction zs with
  | nil => intro st st' h; exact h
  | cons z rest ih => intro st st' h; exact ih (groupStep_same masks groups z h)

/-- The formula `caseBuild` builds is the same clause list as the one `caseBuildWith`
collects for any assignment: the variable count and the clauses do not depend on `p`. -/
theorem caseBuildWith_congr (masks groups : List (List Bool)) (p q : Nat → Bool) :
    (caseBuildWith masks groups p).1 = (caseBuildWith masks groups q).1 ∧
    (caseBuildWith masks groups p).2.1 = (caseBuildWith masks groups q).2.1 := by
  have h := foldGroup_same masks groups (List.range groups.length)
    (st := initSt groups p) (st' := initSt groups q) ⟨rfl, rfl⟩
  unfold caseBuildWith
  dsimp only
  obtain ⟨h1, h2⟩ := h
  exact ⟨h2, by rw [h1]⟩

/-! ### Every variable the formula mentions is at least one

`ClauseLe` bounds each literal from above by the variable count; `VarOk` does the same for the
counter's index entries.  The transport across `shift` needs the matching *lower* bound: a
literal `(v, b)` becomes `(v - 1, b)`, and reading it back as the one-based variable `v` uses
`(v - 1) + 1 = v`, which is an equation only when `1 ≤ v`.

The generator's numbering makes this true by construction -- `pairId n i j = 1 + pairIndex n i j`
is a successor, and every auxiliary variable is allocated as `st.nv + 1` -- so the two
invariants below thread exactly the same way `ClauseLe` and `VarOk` do, and the graph side
supplies the same fact for the pair variables it names in `Cons`. -/

/-- Every literal of every collected clause names a variable numbered at least one. -/
def ClausePos (st : St) : Prop := ∀ c ∈ st.acc, ∀ l ∈ c, 1 ≤ l.1

/-- Every counter entry of a row names a variable numbered at least one. -/
def VarPos (e : List (Nat × Nat)) : Prop := ∀ (j v : Nat), (j, v) ∈ e → 1 ≤ v

theorem clausePos_emit (st : St) (c : Clause) (h : ClausePos st) (hc : ∀ l ∈ c, 1 ≤ l.1) :
    ClausePos (emit st c) := by
  intro d hd l hl
  rw [show (emit st c).acc = dedup c :: st.acc from rfl] at hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hc l (dedup_subset c hl)
  · exact h d hd l hl

theorem clausePos_upd (st : St) (v : Nat) (x : Bool) (h : ClausePos st) :
    ClausePos { st with nv := v, md := upd st.md v x } :=
  fun c hc l hl => h c hc l hl

theorem varPos_look {e : List (Nat × Nat)} {j p : Nat} (h : VarPos e) (hl : look e j = some p) :
    1 ≤ p := h j p (look_mem hl)

theorem varPos_rowFrom (l : Lit) (prev : List (Nat × Nat)) (s : Nat) :
    ∀ (fuel : Nat) (st : St) (K : Nat), VarPos (rowFrom st l prev s fuel K).1 := by
  intro fuel
  induction fuel with
  | zero => intro st K j v hv; exact absurd hv (by simp [rowFrom])
  | succ f ih =>
    intro st K j v hv
    dsimp only [rowFrom] at hv
    rcases List.mem_cons.mp hv with he | he
    · obtain ⟨-, hv'⟩ := (Prod.mk.injEq j v (K - f) (rowStep st l prev s (K - f)).1).mp he
      rw [hv', rowStep_val]
      omega
    · exact ih (rowStep st l prev s (K - f)).2 K j v he

theorem varPos_row (st : St) (l : Lit) (K : Nat) (prev : List (Nat × Nat)) (s : Nat) :
    VarPos (row st l K prev s).1 :=
  varPos_rowFrom l prev s K st K

theorem varPos_stepRow (st : St) (l : Lit) (prev : List (Nat × Nat)) (cap i s : Nat) :
    VarPos (stepRow st l prev cap i s).1 :=
  varPos_row (stepCap st l prev cap) l (min i cap) prev (nextCount st l s)

theorem clausePos_stepConflict (st : St) (prev : List (Nat × Nat)) (v j : Nat)
    (h : ClausePos st) (hvar : VarPos prev) (hv : 1 ≤ v) :
    ClausePos (stepConflict st prev v j) := by
  cases hl : look prev j with
  | none => simpa only [stepConflict, hl] using h
  | some p =>
    simp only [stepConflict, hl]
    refine clausePos_emit st _ h ?_
    intro x hx
    rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1]; exact varPos_look hvar hl
    · rcases List.mem_cons.mp h1 with h2 | h2
      · rw [h2]; exact hv
      · exact absurd h2 (by simp)

theorem clausePos_stepProp (st : St) (l : Lit) (prev : List (Nat × Nat)) (v j : Nat)
    (h : ClausePos st) (hvar : VarPos prev) (hv : 1 ≤ v) (hlv : 1 ≤ l.1) :
    ClausePos (stepProp st l prev v j) := by
  by_cases hj1 : j = 1
  · rw [stepProp_eq_one st l prev v j hj1]
    refine clausePos_emit st _ h ?_
    intro x hx
    rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1]; exact hlv
    · rcases List.mem_cons.mp h1 with h2 | h2
      · rw [h2]; exact hv
      · exact absurd h2 (by simp)
  · cases hl : look prev (j - 1) with
    | none =>
      rw [stepProp_eq_chain_none st l prev v j hj1 hl]
      refine clausePos_emit st _ h ?_
      intro x hx
      rcases List.mem_cons.mp hx with h1 | h1
      · rw [h1]; exact hlv
      · rcases List.mem_cons.mp h1 with h2 | h2
        · rw [h2]; exact hv
        · exact absurd h2 (by simp)
    | some p =>
      rw [stepProp_eq_chain st l prev v j p hj1 hl]
      refine clausePos_emit st _ h ?_
      intro x hx
      rcases List.mem_cons.mp hx with h1 | h1
      · rw [h1]; exact hlv
      · rcases List.mem_cons.mp h1 with h2 | h2
        · rw [h2]; exact varPos_look hvar hl
        · rcases List.mem_cons.mp h2 with h3 | h3
          · rw [h3]; exact hv
          · exact absurd h3 (by simp)

theorem clausePos_rowStep (st : St) (l : Lit) (prev : List (Nat × Nat)) (s j : Nat)
    (h : ClausePos st) (hvar : VarPos prev) (hlv : 1 ≤ l.1) :
    ClausePos (rowStep st l prev s j).2 := by
  rw [rowStep_eq]
  refine clausePos_stepProp _ l prev (st.nv + 1) j
    (clausePos_stepConflict _ prev (st.nv + 1) j (clausePos_upd st (st.nv + 1) (decide (j ≤ s)) h) hvar (by omega))
    hvar (by omega) hlv

theorem clausePos_rowFrom (l : Lit) (prev : List (Nat × Nat)) (s : Nat) (hvar : VarPos prev)
    (hlv : 1 ≤ l.1) :
    ∀ (fuel : Nat) (st : St) (K : Nat), ClausePos st →
      ClausePos (rowFrom st l prev s fuel K).2 := by
  intro fuel
  induction fuel with
  | zero => intro st K h; exact h
  | succ f ih =>
    intro st K h
    dsimp only [rowFrom]
    exact ih (rowStep st l prev s (K - f)).2 K (clausePos_rowStep st l prev s (K - f) h hvar hlv)

theorem clausePos_stepCap (st : St) (l : Lit) (prev : List (Nat × Nat)) (cap : Nat)
    (h : ClausePos st) (hvar : VarPos prev) (hlv : 1 ≤ l.1) :
    ClausePos (stepCap st l prev cap) := by
  cases hl : look prev cap with
  | none => simpa only [stepCap, hl] using h
  | some p =>
    simp only [stepCap, hl]
    refine clausePos_emit st _ h ?_
    intro x hx
    rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1]; exact hlv
    · rcases List.mem_cons.mp h1 with h2 | h2
      · rw [h2]; exact varPos_look hvar hl
      · exact absurd h2 (by simp)

theorem clausePos_stepRow (st : St) (l : Lit) (prev : List (Nat × Nat)) (cap i s : Nat)
    (h : ClausePos st) (hvar : VarPos prev) (hlv : 1 ≤ l.1) :
    ClausePos (stepRow st l prev cap i s).2 :=
  clausePos_rowFrom l prev (nextCount st l s) hvar hlv (min i cap) (stepCap st l prev cap)
    (min i cap) (clausePos_stepCap st l prev cap h hvar hlv)

theorem clausePos_atMostGo (cap : Nat) :
    ∀ (lits : List Lit) (st : St) (i : Nat) (prev : List (Nat × Nat)) (s : Nat),
      ClausePos st → VarPos prev → (∀ l ∈ lits, 1 ≤ l.1) →
      ClausePos (atMostGo st lits cap i prev s) := by
  intro lits
  induction lits with
  | nil => intro st i prev s h _ _; exact h
  | cons l rest ih =>
    intro st i prev s h hvar hpos
    have hlpos : 1 ≤ l.1 := hpos l (List.mem_cons_self ..)
    cases rest with
    | nil =>
      rw [atMostGo_cons_nil]
      exact clausePos_stepCap st l prev cap h hvar hlpos
    | cons r rs =>
      rw [atMostGo_cons_cons]
      exact ih _ (i + 1) _ (nextCount st l s)
        (clausePos_stepRow st l prev cap i s h hvar hlpos)
        (varPos_stepRow st l prev cap i s)
        (fun x hx => hpos x (List.mem_cons_of_mem _ hx))

theorem clausePos_foldNeg (lits : List Lit) (hpos : ∀ l ∈ lits, 1 ≤ l.1) :
    ∀ st, ClausePos st → ClausePos (lits.foldl (fun s l => emit s [neg l]) st) := by
  induction lits with
  | nil => intro st h; exact h
  | cons l rest ih =>
    intro st h
    simp only [List.foldl_cons]
    refine ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) _ ?_
    refine clausePos_emit st [neg l] h ?_
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact hpos l (List.mem_cons_self ..)

theorem clausePos_atMost (st : St) (lits : List Lit) (cap : Nat)
    (h : ClausePos st) (hpos : ∀ l ∈ lits, 1 ≤ l.1) :
    ClausePos (atMost st lits cap) := by
  unfold atMost
  by_cases h1 : cap ≥ lits.length
  · rw [if_pos h1]; exact h
  · rw [if_neg h1]
    by_cases h2 : cap = 0
    · rw [if_pos h2]
      exact clausePos_foldNeg lits hpos st h
    · rw [if_neg h2]
      exact clausePos_atMostGo cap lits st 1 [] 0 h
        (fun j v hv => absurd hv (by simp)) hpos

theorem clausePos_upperC (st : St) (terms : List Lit) (bound : Int)
    (h : ClausePos st) (hpos : ∀ l ∈ terms, 1 ≤ l.1) :
    ClausePos (upperC st terms bound) := by
  unfold upperC
  by_cases hb : bound < 0
  · rw [if_pos hb]
    exact clausePos_emit st [] h (fun x hx => absurd hx (by simp))
  · rw [if_neg hb]
    exact clausePos_atMost st terms bound.toNat h hpos

theorem clausePos_map_neg (terms : List Lit) (hpos : ∀ l ∈ terms, 1 ≤ l.1) :
    ∀ l ∈ terms.map neg, 1 ≤ l.1 := by
  intro l hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  exact hpos m hm

theorem clausePos_equalC (st : St) (terms : List Lit) (count : Int)
    (h : ClausePos st) (hpos : ∀ l ∈ terms, 1 ≤ l.1) :
    ClausePos (equalC st terms count) :=
  clausePos_upperC _ _ _ (clausePos_upperC st terms count h hpos)
    (clausePos_map_neg terms hpos)

theorem clausePos_applyCons (st : St) (c : Cons)
    (h : ClausePos st) (hpos : ∀ l ∈ c.1, 1 ≤ l.1) :
    ClausePos (applyCons st c) := by
  unfold applyCons
  by_cases hb : c.2.2 = true
  · rw [if_pos hb]; exact clausePos_equalC st c.1 c.2.1 h hpos
  · rw [if_neg hb]; exact clausePos_upperC st c.1 c.2.1 h hpos

theorem clausePos_foldCons (cs : List Cons) (hpos : ∀ c ∈ cs, ∀ l ∈ c.1, 1 ≤ l.1) :
    ∀ st, ClausePos st → ClausePos (cs.foldl applyCons st) := by
  induction cs with
  | nil => intro st h; exact h
  | cons c rest ih =>
    intro st h
    simp only [List.foldl_cons]
    refine ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) _ ?_
    exact clausePos_applyCons st c h (hpos c (List.mem_cons_self ..))

theorem clausePos_groupStep (masks groups : List (List Bool)) (z : Nat) (st : St)
    (h : ClausePos st)
    (hpos : ∀ c ∈ groupCons masks groups z, ∀ l ∈ c.1, 1 ≤ l.1) :
    ClausePos (groupStep masks groups z st) :=
  clausePos_foldCons _ hpos st h

theorem clausePos_foldGroup (masks groups : List (List Bool)) :
    ∀ (zs : List Nat) (st : St), ClausePos st →
      (∀ z ∈ zs, ∀ c ∈ groupCons masks groups z, ∀ l ∈ c.1, 1 ≤ l.1) →
      ClausePos (zs.foldl (fun st z => groupStep masks groups z st) st) := by
  intro zs
  induction zs with
  | nil => intro st h _; exact h
  | cons z rest ih =>
    intro st h hpos
    simp only [List.foldl_cons]
    refine ih _ ?_ ?_
    · exact clausePos_groupStep masks groups z st h (hpos z (List.mem_cons_self ..))
    · exact fun x hx => hpos x (List.mem_cons_of_mem _ hx)

/-- The builder's clause list has no variable numbered zero, provided the constraints it
counts do not. -/
theorem caseBuildWith_clausePos (masks groups : List (List Bool)) (p : Nat → Bool)
    (hpos : ∀ z ∈ List.range groups.length, ∀ c ∈ groupCons masks groups z,
      ∀ l ∈ c.1, 1 ≤ l.1) :
    ∀ c ∈ (caseBuildWith masks groups p).2.1, ∀ l ∈ c, 1 ≤ l.1 := by
  have h0 : ClausePos (initSt groups p) := fun c hc => absurd hc (by simp [initSt])
  have h := clausePos_foldGroup masks groups (List.range groups.length) (initSt groups p) h0 hpos
  intro c hc
  simp only [caseBuildWith] at hc ⊢
  exact h c (List.mem_reverse.mp hc)

/-! ### Across `shift`

Inside the generator every identifier is the number the DIMACS header counts, starting at
one; `CaseCNF.shift` subtracts one at the very end so the clause list can be read as
zero-based indices.  The assignment has to cross that step too.

The graph's own assignment is indexed by the DIMACS ids -- pair variable `pairId n z w` is a
number between `1` and `153` -- so it is `a := fun w => p (w + 1)` that satisfies the shifted
clauses, provided every literal the generator emits has `1 ≤ l.1`.  That last side condition is
a fact about the generator's numbering, and the graph side supplies it along with `Good`. -/

/-- A clause is true after `shift` exactly when it is true before, under the shifted
assignment. -/
theorem holdsB_shift (p : Nat → Bool) (c : Clause) (hpos : ∀ l ∈ c, 1 ≤ l.1) :
    holdsB (fun w => p (w + 1)) (shift c) = holdsB p c := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨m, hm, hv⟩ := (holdsB_eq_true_iff _ (shift c)).mp h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    refine (holdsB_eq_true_iff p c).mpr ⟨l, hl, ?_⟩
    simpa [Nat.sub_add_cancel (hpos l hl)] using hv
  · intro h
    obtain ⟨l, hl, hv⟩ := (holdsB_eq_true_iff p c).mp h
    refine (holdsB_eq_true_iff _ (shift c)).mpr ⟨(l.1 - 1, l.2), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨l, hl, rfl⟩
    · simpa [Nat.sub_add_cancel (hpos l hl)] using hv

/-- The same, clause list by clause list: a `CNF` transcribed from one-based ids is satisfied
by the shifted assignment. -/
theorem eval_shift {cs : List Clause} {p : Nat → Bool}
    (h : ∀ c ∈ cs, holdsB p c = true) (hpos : ∀ c ∈ cs, ∀ l ∈ c, 1 ≤ l.1) :
    CNF.eval (fun w => p (w + 1)) (⟨((cs.map shift).map CNF.Clause.ofLiterals).toArray⟩ : CNF Nat) = true := by
  refine eval_of_all ?_
  rw [List.all_eq_true]
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact (holdsB_shift p c0 (hpos c0 hc0)).trans (h c0 hc0)

/-- **The model `realize` needs, in `CNF.eval` form.**  The assignment read off the builder
that counted with `p` satisfies the formula `caseCNFList` transcribes, which was built with no
assignment at all -- `caseBuildWith_congr` is what lets the two meet.

The only hypothesis the graph has to supply is `Good` for every constraint of every outside
vertex: the literal bounds and the positivity of the identifiers follow from the generator's
numbering (`groupCons_terms_le`, `groupCons_terms_pos`), because the eighteen outside vertices
are what `groups.length` counts. -/
theorem caseBuildWith_eval (masks groups : List (List Bool)) (p : Nat → Bool)
    (hlen : groups.length = 18)
    (hg : ∀ z ∈ List.range groups.length, ∀ c ∈ groupCons masks groups z, Good p c) :
    CNF.eval (fun w => (caseBuildWith masks groups p).2.2 (w + 1))
      (⟨((caseCNFList masks groups).map CNF.Clause.ofLiterals).toArray⟩ : CNF Nat) = true := by
  have hN : 153 = groups.length * (groups.length - 1) / 2 := by
    rw [hlen]
  have hl : ∀ z ∈ List.range groups.length, ∀ c ∈ groupCons masks groups z,
      ∀ l ∈ c.1, l.1 ≤ 153 := by
    intro z hz c hc l hl'
    exact groupCons_terms_le masks groups z (by rw [← hlen]; exact List.mem_range.mp hz)
      hlen c hc l hl'
  have hpos : ∀ z ∈ List.range groups.length, ∀ c ∈ groupCons masks groups z,
      ∀ l ∈ c.1, 1 ≤ l.1 :=
    fun z _ c hc l hl' => groupCons_terms_pos masks groups z c hc l hl'
  obtain ⟨-, hcs⟩ := caseBuildWith_congr masks groups p (fun _ => false)
  have hmodel := caseBuildWith_model masks groups p 153 hN hg hl
  have hposCS := caseBuildWith_clausePos masks groups p hpos
  simp only [caseCNFList, caseBuild]
  rw [← hcs]
  refine eval_shift (p := (caseBuildWith masks groups p).2.2) ?_ ?_
  · intro c hc
    exact hmodel c hc
  · intro c hc
    exact hposCS c hc

end LeapsInBounds.Proofs.SevenLow.Assign
