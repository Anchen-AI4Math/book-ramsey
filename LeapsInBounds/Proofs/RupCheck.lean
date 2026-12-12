module

public import Std.Sat.CNF.Dimacs

@[expose] public section

/-!
# A kernel-evaluable RUP checker, with its soundness proof

The 109-edge branch of the preprint is certified by 19 LRAT files whose steps are all
RUP additions (no RAT step, no deletion), so only the RUP half of LRAT is needed here.

`Std.Tactic.BVDecide.LRAT.check` is the reference implementation, but it is not
*evaluable by the kernel* on a `CNF Nat`: its conversion path `CNF.convertLRAT` runs
through `CNF.relabelFin`, which branches on a `Decidable (∃ v, VarMem v f)` whose
witness is produced by `Exists.choose`, and the kernel will not reduce that `dite`.
This was measured rather than assumed: `by decide` and `rfl` both stop at the `dite`,
while `#reduce` at `.all` transparency succeeds.  `Array.size` on a computed array is
refused in the same way, so the standard library's `DefaultFormula` layer is out of
reach for `decide` as a whole.

This module therefore reimplements the *RUP fragment only*, over `List`, and proves
its soundness from first principles.  Nothing is trusted: the checker is a plain
recursive function on lists, `checkSteps_sound` is a theorem proved here, and the
acceptance of a concrete certificate is a `decide` in the kernel on literal data.

## The algorithm

`analyze a c` classifies a clause under a partial assignment: every literal false
(`conflict`), some literal true (`sat`), exactly one literal unassigned (`unit l`), or
at least two unassigned and none true (`multi`).

`rupGo db a hs` walks the hint list.  A `conflict` is the success condition of a RUP
step, a `sat` witness is skipped, a `unit l` extends the assignment with `l`, and
`multi` — like an out-of-range hint or an exhausted hint list — is failure.

`negate c` is the partial assignment falsifying every literal of `c`, so a RUP step
succeeds exactly when propagation from `negate c` reaches a conflict, which says that
`c` is entailed by `db`.

## What is proved

* `rupGo_contradiction`: propagation from `a` to a conflict refutes every total
  assignment that agrees with `a` and satisfies the database.
* `checkSteps_sound`: a fully accepted certificate whose last step adds the empty
  clause leaves the database without a model.
* `unsat_of_check`: the same statement for a `CNF Nat` built from the literal clause
  list, i.e. `cnf.Unsat` with no hypothesis about the certificate.
-/

namespace LeapsInBounds.Proofs.Rup

open Std.Sat

/-- A literal: a variable together with the value it must take. -/
abbrev Lit := Nat × Bool

/-- A clause: a list of literals. -/
abbrev Clause := List Lit

/-- A clause database in DIMACS order; a hint `h` names entry `h - 1`. -/
abbrev DB := List Clause

/-- A partial assignment.  `none` is "not yet assigned", which is what makes unit
propagation meaningful: a total function `Nat → Bool` cannot record ignorance. -/
abbrev Asg := Nat → Option Bool

/-- The total assignment `b` agrees with the partial assignment `a` wherever the
latter has an opinion. -/
def Extends (b : Nat → Bool) (a : Asg) : Prop := ∀ v x, a v = some x → b v = x

/-- `b` satisfies the clause: some literal of `c` takes its value under `b`. -/
def holdsB (b : Nat → Bool) (c : Clause) : Bool := c.any (fun l => b l.1 == l.2)

/-- `b` satisfies every clause of the database. -/
def holdsAllB (b : Nat → Bool) (db : DB) : Bool := db.all (fun c => holdsB b c)

/-- The literal takes the value `v` under `a`. -/
def litIs (a : Asg) (l : Lit) (v : Bool) : Bool := a l.1 == some v

/-- The literal is true under `a`. -/
def litTrue (a : Asg) (l : Lit) : Bool := litIs a l l.2

/-- The literal is false under `a`. -/
def litFalse (a : Asg) (l : Lit) : Bool := litIs a l (!l.2)

/-- Extend `a` by the literal `l`. -/
def assign (a : Asg) (l : Lit) : Asg := fun v => if v = l.1 then some l.2 else a v

/-- The partial assignment falsifying every literal of `c`, built by recursion so that
its specification below is a structural induction rather than a fact about `find?`. -/
def negate : Clause → Asg
  | [] => fun _ => none
  | (v, p) :: ls => fun w => if w = v then some (!p) else negate ls w

/-- How a clause looks under a partial assignment. -/
inductive Res
  /-- every literal is false -/
  | conflict
  /-- some literal is true -/
  | sat
  /-- exactly one literal is unassigned and the rest are false -/
  | unit (l : Lit)
  /-- at least two literals are unassigned and none is true -/
  | multi
deriving DecidableEq, Inhabited

/-- Classify `c` under `a`. -/
def analyze (a : Asg) : Clause → Res
  | [] => .conflict
  | l :: ls =>
    if litTrue a l then .sat
    else if litFalse a l then analyze a ls
    else
      match analyze a ls with
      | .conflict => .unit l
      | .unit _ => .multi
      | .multi => .multi
      | .sat => .sat

/-- One step of a certificate: add `clause`, justified by `hints`. -/
structure Step where
  clause : Clause
  hints : List Nat

/-- Unit propagation along an explicit hint list.  Deliberately *self*-recursive: a
`mutual` block compiles to an auxiliary whose reduction the kernel refuses, which would
make `by decide` on a concrete certificate impossible. -/
def rupGo (db : DB) (a : Asg) : List Nat → Bool
  | [] => false
  | h :: hs =>
    match db[h - 1]? with
    | none => false
    | some c =>
      match analyze a c with
      | .conflict => true
      | .sat => rupGo db a hs
      | .unit l => rupGo db (assign a l) hs
      | .multi => false

/-- Check a whole certificate.  The last step must add the empty clause and every step
must be a RUP consequence of the database built so far. -/
def checkSteps (db : DB) : List Step → Bool
  | [] => false
  | [s] => rupGo db (negate s.clause) s.hints && s.clause.isEmpty
  | s :: ss => rupGo db (negate s.clause) s.hints && checkSteps (db ++ [s.clause]) ss

/-! ### Reading the classification -/

theorem analyze_sat {a : Asg} {c : Clause} (h : analyze a c = .sat) :
    ∃ l ∈ c, litTrue a l = true := by
  induction c with
  | nil => simp [analyze] at h
  | cons l ls ih =>
    unfold analyze at h
    by_cases ht : litTrue a l = true
    · rw [if_pos ht] at h
      exact ⟨l, List.mem_cons_self .., ht⟩
    · rw [if_neg ht] at h
      by_cases hf : litFalse a l = true
      · rw [if_pos hf] at h
        obtain ⟨l', hl', hlt⟩ := ih h
        exact ⟨l', List.mem_cons_of_mem _ hl', hlt⟩
      · rw [if_neg hf] at h
        cases hres : analyze a ls with
        | conflict => rw [hres] at h; cases h
        | sat =>
          obtain ⟨l', hl', hlt⟩ := ih hres
          exact ⟨l', List.mem_cons_of_mem _ hl', hlt⟩
        | unit u => rw [hres] at h; cases h
        | multi => rw [hres] at h; cases h

theorem analyze_conflict {a : Asg} {c : Clause} (h : analyze a c = .conflict) :
    ∀ l ∈ c, litFalse a l = true := by
  induction c with
  | nil => intro l hl; cases hl
  | cons l ls ih =>
    unfold analyze at h
    intro l' hl'
    by_cases ht : litTrue a l = true
    · rw [if_pos ht] at h; cases h
    · rw [if_neg ht] at h
      by_cases hf : litFalse a l = true
      · rw [if_pos hf] at h
        rcases List.mem_cons.mp hl' with rfl | htl
        · exact hf
        · exact ih h l' htl
      · rw [if_neg hf] at h
        cases hres : analyze a ls with
        | conflict => rw [hres] at h; cases h
        | sat => rw [hres] at h; cases h
        | unit u => rw [hres] at h; cases h
        | multi => rw [hres] at h; cases h

theorem analyze_unit {a : Asg} {c : Clause} {l : Lit} (h : analyze a c = .unit l) :
    l ∈ c ∧ litFalse a l = false ∧ ∀ l' ∈ c, l' ≠ l → litFalse a l' = true := by
  induction c with
  | nil => simp [analyze] at h
  | cons m ms ih =>
    unfold analyze at h
    by_cases ht : litTrue a m = true
    · rw [if_pos ht] at h; cases h
    · rw [if_neg ht] at h
      by_cases hf : litFalse a m = true
      · rw [if_pos hf] at h
        obtain ⟨hmem, hlf, hrest⟩ := ih h
        refine ⟨List.mem_cons_of_mem _ hmem, hlf, ?_⟩
        intro l' hl' hne
        rcases List.mem_cons.mp hl' with heq | htl
        · rw [heq]; exact hf
        · exact hrest l' htl hne
      · rw [if_neg hf] at h
        cases hres : analyze a ms with
        | conflict =>
          rw [hres] at h
          have hlm : m = l := by
            have hunit := h
            simp only [Res.unit.injEq] at hunit
            exact hunit
          subst hlm
          have hfm : litFalse a m = false := by
            cases hh : litFalse a m
            · rfl
            · rw [hh] at hf; exact absurd rfl hf
          refine ⟨List.mem_cons_self .., hfm, ?_⟩
          intro l' hl' hne
          rcases List.mem_cons.mp hl' with heq | htl
          · rw [heq] at hne; exact absurd rfl hne
          · exact analyze_conflict hres l' htl
        | sat => rw [hres] at h; cases h
        | unit u => rw [hres] at h; cases h
        | multi => rw [hres] at h; cases h

/-! ### Agreement lemmas -/

theorem litTrue_of_extends {a : Asg} {b : Nat → Bool} (hext : Extends b a) {l : Lit}
    (h : litTrue a l = true) : b l.1 = l.2 := by
  have h' : a l.1 = some l.2 := by simpa [litTrue, litIs] using h
  exact hext l.1 l.2 h'

theorem litFalse_of_extends {a : Asg} {b : Nat → Bool} (hext : Extends b a) {l : Lit}
    (h : litFalse a l = true) : b l.1 = !l.2 := by
  have h' : a l.1 = some (!l.2) := by simpa [litFalse, litIs] using h
  exact hext l.1 (!l.2) h'

theorem extends_assign {a : Asg} {b : Nat → Bool} (hext : Extends b a) {l : Lit}
    (hv : b l.1 = l.2) : Extends b (assign a l) := by
  intro v x hvx
  by_cases hvl : v = l.1
  · have hx : l.2 = x := by
      rw [hvl] at hvx
      simpa [assign] using hvx
    rw [hvl, hv]
    exact hx
  · have ha : a v = some x := by simpa [assign, hvl] using hvx
    exact hext v x ha

/-- If every literal of `c` other than `l` is false under `b`, then `b` can only
satisfy `c` through `l`. -/
theorem beq_of_holds_unit {b : Nat → Bool} {c : Clause} {l : Lit}
    (hall : ∀ l' ∈ c, l' ≠ l → b l'.1 = !l'.2) (hholds : holdsB b c = true) :
    b l.1 = l.2 := by
  obtain ⟨l', hl', hb⟩ := List.any_eq_true.mp hholds
  rw [beq_iff_eq] at hb
  by_cases hne : l' = l
  · rw [hne] at hb; exact hb
  · have hc := hall l' hl' hne
    rw [hc] at hb
    cases hl2 : l'.2
    · simp [hl2] at hb
    · simp [hl2] at hb

/-! ### The soundness theorem -/

theorem rupGo_contradiction (db : DB) (hs : List Nat) (a : Asg) (b : Nat → Bool)
    (hext : Extends b a) (hdb : holdsAllB b db = true) (h : rupGo db a hs = true) :
    False := by
  induction hs generalizing a with
  | nil => simp [rupGo] at h
  | cons hd tl ih =>
    rw [rupGo] at h
    cases hlook : db[hd - 1]? with
    | none => simp only [hlook] at h; exact absurd h (by simp)
    | some c =>
      cases hres : analyze a c with
      | conflict =>
        have hmem : c ∈ db := List.mem_of_getElem? hlook
        have hc := List.all_eq_true.mp hdb c hmem
        obtain ⟨l, hl, hlt⟩ := List.any_eq_true.mp hc
        rw [beq_iff_eq] at hlt
        have hfalse := analyze_conflict hres l hl
        rw [litFalse_of_extends hext hfalse] at hlt
        cases hl2 : l.2 <;> simp at hlt
      | sat =>
        simp only [hlook, hres] at h
        exact ih a hext h
      | unit l =>
        have hmem : c ∈ db := List.mem_of_getElem? hlook
        have hc := List.all_eq_true.mp hdb c hmem
        obtain ⟨hlc, hlf, hrest⟩ := analyze_unit hres
        have hb : b l.1 = l.2 :=
          beq_of_holds_unit (fun l' hl' hne => litFalse_of_extends hext (hrest l' hl' hne)) hc
        simp only [hlook, hres] at h
        exact ih (assign a l) (extends_assign hext hb) h
      | multi =>
        simp only [hlook, hres] at h
        exact absurd h (by simp)

/-- `negate` really falsifies every literal of the clause. -/
theorem negate_spec {c : Clause} {b : Nat → Bool} (hf : ∀ l ∈ c, b l.1 = !l.2) :
    ∀ v x, negate c v = some x → b v = x := by
  induction c with
  | nil => intro v x h; simp [negate] at h
  | cons l ls ih =>
    intro v x h
    obtain ⟨lv, lp⟩ := l
    simp only [negate] at h
    by_cases hv : v = lv
    · rw [if_pos hv] at h
      simp only [Option.some.injEq] at h
      rw [← h, hv]
      exact hf (lv, lp) (List.mem_cons_self ..)
    · rw [if_neg hv] at h
      exact ih (fun l' hl' => hf l' (List.mem_cons_of_mem _ hl')) v x h

/-- A single RUP step: the clause is entailed by the database. -/
theorem rupGo_entails (db : DB) (c : Clause) (hs : List Nat)
    (h : rupGo db (negate c) hs = true) :
    ∀ b : Nat → Bool, holdsAllB b db = true → holdsB b c = true := by
  intro b hdb
  cases hc : holdsB b c with
  | true => rfl
  | false =>
    exfalso
    have hfalse : ∀ l ∈ c, b l.1 = !l.2 := by
      intro l hl
      cases hbe : (b l.1 == l.2) with
      | false =>
        cases hl2 : l.2
        · cases hbv : b l.1
          · simp [hbv, hl2] at hbe
          · rfl
        · cases hbv : b l.1
          · rfl
          · simp [hbv, hl2] at hbe
      | true =>
        have hone : holdsB b c = true := List.any_eq_true.mpr ⟨l, hl, hbe⟩
        rw [hc] at hone
        exact absurd hone (by simp)
    have hext : Extends b (negate c) := negate_spec hfalse
    exact rupGo_contradiction db hs (negate c) b hext hdb h

/-- Appending one clause to a database multiplies its truth value by that clause. -/
theorem all_append_one (b : Nat → Bool) (db : DB) (c : Clause) :
    (db ++ [c]).all (fun c => holdsB b c)
      = (db.all (fun c => holdsB b c) && holdsB b c) := by
  induction db with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, List.all_cons, ih, Bool.and_assoc]

/-- Adding an entailed clause does not change the models. -/
theorem holdsAllB_append {b : Nat → Bool} {db : DB} {c : Clause}
    (hdb : holdsAllB b db = true) (hc : holdsB b c = true) :
    holdsAllB b (db ++ [c]) = true := by
  rw [holdsAllB, all_append_one]
  rw [show db.all (fun c => holdsB b c) = true from hdb, hc]
  rfl

/-- A certificate whose last step adds the empty clause leaves the database without a
model. -/
theorem checkSteps_sound (db : DB) (steps : List Step)
    (h : checkSteps db steps = true) (b : Nat → Bool) : holdsAllB b db = false := by
  cases hdb : holdsAllB b db with
  | false => rfl
  | true => exact absurd (checkSteps_core db steps h b hdb) (by simp)
where
  /-- The core statement: acceptance and a model are incompatible. -/
  checkSteps_core : (db : DB) → (steps : List Step) → checkSteps db steps = true →
    ∀ b : Nat → Bool, holdsAllB b db = true → False
  | _, [], h, _, _ => by simp [checkSteps] at h
  | db, [s], h, b, hdb => by
    simp only [checkSteps, Bool.and_eq_true] at h
    obtain ⟨hrup, hemp⟩ := h
    have hent := rupGo_entails db s.clause s.hints hrup b hdb
    have hempty : s.clause = [] := List.isEmpty_iff.mp hemp
    rw [hempty] at hent
    simp [holdsB] at hent
  | db, s :: s' :: ss, h, b, hdb => by
    simp only [checkSteps, Bool.and_eq_true] at h
    obtain ⟨hrup, hrest⟩ := h
    have hent := rupGo_entails db s.clause s.hints hrup b hdb
    exact checkSteps_core (db ++ [s.clause]) (s' :: ss) hrest b (holdsAllB_append hdb hent)

/-! ### From a clause list to `CNF.Unsat` -/

theorem clause_eval_eq {a : Nat → Bool} {c : CNF.Clause Nat} :
    c.eval a = holdsB a c := rfl

theorem holds_of_eval {cnf : CNF Nat} {a : Nat → Bool} (h : cnf.eval a = true) :
    holdsAllB a cnf.clauses.toList = true := by
  have hall : cnf.clauses.all (fun c => c.eval a) = true := h
  have hlist : cnf.clauses.toList.all (fun c => c.eval a) = true := by
    simpa using hall
  simpa [holdsAllB, clause_eval_eq] using hlist

/-- **The kernel-level interface.**  A checked certificate for this clause list makes
every `CNF` built from it unsatisfiable; no hypothesis about the certificate remains. -/
theorem unsat_of_check (cs : List Clause) (steps : List Step)
    (h : checkSteps cs steps = true) : CNF.Unsat (⟨cs.toArray⟩ : CNF Nat) := by
  intro a
  have hb : holdsAllB a (⟨cs.toArray⟩ : CNF Nat).clauses.toList = false := by
    rw [List.toList_toArray]
    exact checkSteps_sound cs steps h a
  have hev : (⟨cs.toArray⟩ : CNF Nat).eval a = false := by
    cases he : (⟨cs.toArray⟩ : CNF Nat).eval a with
    | false => rfl
    | true =>
      have hb' : holdsAllB a (⟨cs.toArray⟩ : CNF Nat).clauses.toList = true :=
        holds_of_eval he
      rw [hb'] at hb
      exact absurd hb (by simp)
  exact hev

end LeapsInBounds.Proofs.Rup
