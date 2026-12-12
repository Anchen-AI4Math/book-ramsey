module

public import LeapsInBounds.Proofs.RupCheck

@[expose] public section

/-!
# Replaying a certificate one step at a time, against only the clauses each step names

`RupCheck` checks a certificate against a database that grows by `db ++ [clause]`.  That is
the right *statement* — the soundness proof of `RupCheck` is exactly the argument that
matters — but it is the wrong *computation*: every step re-reads the whole literal clause
list, and a kernel `decide` over a ten-thousand-clause literal list costs roughly a hundred
megabytes, so a two-hundred-step certificate runs out of memory before it finishes.

This module keeps the soundness argument and changes only what the kernel has to look at.
An LRAT hint is an id, and an id names one clause:

* `1 .. n` are the clauses of the original formula;
* `n + 1, n + 2, …` are the clauses added by the earlier steps, in order.

`resolve` turns an id into that clause, so a step is checked against the two or three
clauses it actually names instead of against the whole database.  The kernel cost of a step
becomes proportional to the size of its own hint list, and a certificate of any length is
a chain of small, independent checks.

## What is still proved, and what is now assumed

Nothing about *which* clause an id names is assumed: `resolve` computes it from the literal
original clause list and the literal prefix of already-added clauses, and `stepOk` requires
every hint id to resolve (`hintOk`).  The soundness theorem is then the same induction as
in `RupCheck`: `checkSteps_entails` says every added clause is entailed by the original
formula — which is what makes the dropped deletion lines irrelevant, see the note there —
and `checkSteps_sound` turns the final empty clause into `CNF.Unsat`.

## The equation lemmas are `rfl`

`checkFrom_cons` and `checkFrom_last` expose one step at a time and hold by reduction.  This
is what lets a generated module spend one kernel `decide` per step: the chain of `rw`s is
pure bookkeeping, and every claim that is actually *checked* is a `stepOk` on literal data.
-/

namespace LeapsInBounds.Proofs.Rup.Resolve

open Std.Sat

/-! ### Resolving an id -/

/-- Positional lookup, by structural recursion.

Deliberately *not* `List.getElem?`: that is `if h : i < l.length then some l[i] else none`,
so every lookup asks the kernel to build a `Decidable (i < 10562)` instance and a `Fin`, and
on a ten-thousand-clause literal list that costs both a proof term and a second traversal per
call.  `nth` is a plain match, so a lookup is exactly `i` match steps and nothing else. -/
def nth : List Clause → Nat → Option Clause
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: t, j + 1 => nth t j

theorem nth_mem {d : List Clause} {j : Nat} {c : Clause} (h : nth d j = some c) : c ∈ d := by
  induction d generalizing j with
  | nil => simp [nth] at h
  | cons e t ih =>
    cases j with
    | zero => simp [nth] at h; rw [h]; exact List.mem_cons_self ..
    | succ j => exact List.mem_cons_of_mem _ (ih h)

/-- The clause an LRAT id names, given the original clause list `cs` (whose length `n` is
passed explicitly so that the kernel does not recount it) and the clauses added so far,
`pre`.  Ids are one-based, as in the format. -/
def resolve (cs : List Clause) (n : Nat) (pre : List Clause) (i : Nat) : Option Clause :=
  if i ≥ n + 1 then nth pre (i - n - 1)
  else if i ≥ 1 then nth cs (i - 1)
  else none

theorem resolve_mem {cs : List Clause} {n : Nat} {pre : List Clause} {i : Nat} {c : Clause}
    (h : resolve cs n pre i = some c) : c ∈ cs ∨ c ∈ pre := by
  unfold resolve at h
  split at h
  · exact Or.inr (nth_mem h)
  · split at h
    · exact Or.inl (nth_mem h)
    · simp at h

/-- The clauses a hint list names, in the order the hints give them. -/
def resolveAll (cs : List Clause) (n : Nat) (pre : List Clause) : List Nat → List Clause
  | [] => []
  | i :: is => (resolve cs n pre i).toList ++ resolveAll cs n pre is

/-! ### Boolean bookkeeping about clause lists -/

theorem all_append (b : Nat → Bool) (d e : DB) :
    (d ++ e).all (fun c => holdsB b c)
      = (d.all (fun c => holdsB b c) && e.all (fun c => holdsB b c)) := by
  induction d with
  | nil => rfl
  | cons c ds ih => simp only [List.cons_append, List.all_cons, ih, Bool.and_assoc]

theorem holdsAllB_append (b : Nat → Bool) (d e : DB) :
    holdsAllB b (d ++ e) = (holdsAllB b d && holdsAllB b e) :=
  all_append b d e

theorem holdsAllB_singleton (b : Nat → Bool) (c : Clause) :
    holdsAllB b [c] = holdsB b c := by
  simp [holdsAllB]

/-- Every clause a hint list names is satisfied, provided the original formula is and
provided everything already added is. -/
theorem holdsAllB_resolveAll {b : Nat → Bool} {cs : List Clause} {n : Nat}
    {pre : List Clause} (hc : holdsAllB b cs = true)
    (hp : ∀ c ∈ pre, holdsB b c = true) (is : List Nat) :
    holdsAllB b (resolveAll cs n pre is) = true := by
  induction is with
  | nil => simp [resolveAll, holdsAllB]
  | cons i rest ih =>
    simp only [resolveAll]
    cases hr : resolve cs n pre i with
    | none => simpa [hr] using ih
    | some c =>
      rw [show (some c).toList = [c] from rfl, holdsAllB_append, holdsAllB_singleton]
      rcases resolve_mem hr with hmem | hmem
      · simp [List.all_eq_true.mp hc c hmem, ih]
      · simp [hp c hmem, ih]

/-! ### One step -/

/-- Every hint id of the step resolves.  Without this, the resolved clause list would be
shorter than the hint list and the positions would stop meaning anything. -/
def hintOk (cs : List Clause) (n : Nat) (pre : List Clause) (s : Step) : Bool :=
  s.hints.all (fun i => (resolve cs n pre i).isSome)

theorem resolveAll_length {cs : List Clause} {n : Nat} {pre : List Clause} :
    ∀ is : List Nat, is.all (fun i => (resolve cs n pre i).isSome) = true →
      (resolveAll cs n pre is).length = is.length
  | [], _ => rfl
  | i :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [resolveAll]
    cases hr : resolve cs n pre i with
    | none => simp [hr] at h
    | some c =>
      rw [show (some c).toList = [c] from rfl, List.length_append, resolveAll_length rest h.2]
      exact Nat.add_comm 1 rest.length

/-- One step is accepted when every hint resolves and unit propagation along those clauses
refutes the negation of the step's clause.  The propagation indices are `1 .. |hints|`,
because the clause list handed to `rupGo` is exactly the resolved list. -/
def stepOk (cs : List Clause) (n : Nat) (pre : List Clause) (s : Step) : Bool :=
  hintOk cs n pre s &&
    rupGo (resolveAll cs n pre s.hints) (negate s.clause)
      ((List.range s.hints.length).map (fun k => k + 1))

/-- A single accepted step adds a clause entailed by the original formula together with
everything already added. -/
theorem stepOk_entails {cs : List Clause} {n : Nat} {pre : List Clause} {s : Step}
    {b : Nat → Bool} (hc : holdsAllB b cs = true)
    (hp : ∀ c ∈ pre, holdsB b c = true) (h : stepOk cs n pre s = true) :
    holdsB b s.clause = true := by
  simp only [stepOk, Bool.and_eq_true] at h
  exact rupGo_entails _ _ _ h.2 b (holdsAllB_resolveAll hc hp s.hints)

/-! ### The whole certificate -/

/-- Check a certificate, carrying the clauses added so far as a prefix.  The last step must
add the empty clause. -/
def checkFrom (cs : List Clause) (n : Nat) (pre : List Clause) (steps : List Step) : Bool :=
  match steps with
  | [] => false
  | [s] => stepOk cs n pre s && s.clause.isEmpty
  | s :: s' :: ss => stepOk cs n pre s && checkFrom cs n (pre ++ [s.clause]) (s' :: ss)

/-- A certificate must be non-empty and its last step must add the empty clause. -/
theorem checkFrom_cons (cs : List Clause) (n : Nat) (pre : List Clause) (s s' : Step)
    (ss : List Step) :
    checkFrom cs n pre (s :: s' :: ss) =
      (stepOk cs n pre s && checkFrom cs n (pre ++ [s.clause]) (s' :: ss)) :=
  rfl

theorem checkFrom_last (cs : List Clause) (n : Nat) (pre : List Clause) (s : Step) :
    checkFrom cs n pre [s] = (stepOk cs n pre s && s.clause.isEmpty) :=
  rfl

/-- The certificate checker, at the top level: the original clause list plays the role of
the database prefix of length zero. -/
def checkSteps (cs : List Clause) (steps : List Step) : Bool :=
  checkFrom cs cs.length [] steps

/-! ### Soundness -/

/-- **Every clause the certificate adds is entailed by the original formula.**  This is the
statement that makes the dropped deletion lines harmless, and it is stronger than the LRAT
specification asks for: the specification only requires each addition to follow from the
database as it stands *after* the deletions, whereas this says each addition follows from
the original clauses together with the earlier additions, with nothing removed.  A
certificate accepted here therefore refutes the original formula outright, whatever the
deletion lines said. -/
theorem checkFrom_entails (cs : List Clause) (n : Nat) (pre : List Clause) (steps : List Step)
    (h : checkFrom cs n pre steps = true) :
    ∀ b : Nat → Bool, holdsAllB b cs = true → (∀ c ∈ pre, holdsB b c = true) →
      ∀ s ∈ steps, holdsB b s.clause = true := by
  induction steps generalizing pre with
  | nil => rw [checkFrom] at h; exact absurd h (by simp)
  | cons s ss ih =>
    cases ss with
    | nil =>
      rw [checkFrom_last] at h
      simp only [Bool.and_eq_true] at h
      intro b hc hp t ht
      rw [List.mem_singleton.mp ht]
      exact stepOk_entails hc hp h.1
    | cons s' ss' =>
      rw [checkFrom_cons] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hs1, hrest⟩ := h
      intro b hc hp t ht
      have hent := stepOk_entails (cs := cs) (n := n) (pre := pre) hc hp hs1
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact hent
      · refine ih (pre ++ [s.clause]) hrest b hc ?_ t hmem
        intro c hcm
        rcases List.mem_append.mp hcm with h1 | h1
        · exact hp c h1
        · rw [List.mem_singleton.mp h1]; exact hent

/-- An accepted certificate leaves the original formula without a model. -/
theorem checkFrom_sound (cs : List Clause) (n : Nat) (pre : List Clause) (steps : List Step)
    (h : checkFrom cs n pre steps = true) :
    ∀ b : Nat → Bool, holdsAllB b cs = true → (∀ c ∈ pre, holdsB b c = true) → False := by
  induction steps generalizing pre with
  | nil => rw [checkFrom] at h; exact absurd h (by simp)
  | cons s ss ih =>
    cases ss with
    | nil =>
      rw [checkFrom_last] at h
      simp only [Bool.and_eq_true] at h
      intro b hc hp
      have hent := stepOk_entails hc hp h.1
      have hempty : s.clause = [] := List.isEmpty_iff.mp h.2
      rw [hempty] at hent
      simp [holdsB] at hent
    | cons s' ss' =>
      rw [checkFrom_cons] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hs1, hrest⟩ := h
      intro b hc hp
      have hent := stepOk_entails (cs := cs) (n := n) (pre := pre) hc hp hs1
      refine ih (pre ++ [s.clause]) hrest b hc ?_
      intro c hcm
      rcases List.mem_append.mp hcm with h1 | h1
      · exact hp c h1
      · rw [List.mem_singleton.mp h1]; exact hent

theorem checkSteps_sound (cs : List Clause) (steps : List Step)
    (h : checkSteps cs steps = true) (b : Nat → Bool) : holdsAllB b cs = false := by
  cases hb : holdsAllB b cs with
  | false => rfl
  | true =>
    exact absurd (checkFrom_sound cs cs.length [] steps h b hb (by simp)) (by simp)

/-! ### To `CNF.Unsat` -/

theorem clause_eval_eq' {a : Nat → Bool} {c : CNF.Clause Nat} :
    c.eval a = holdsB a c := rfl

theorem holds_of_eval' {cnf : CNF Nat} {a : Nat → Bool} (h : cnf.eval a = true) :
    holdsAllB a cnf.clauses.toList = true := by
  have hall : cnf.clauses.all (fun c => c.eval a) = true := h
  have hlist : cnf.clauses.toList.all (fun c => c.eval a) = true := by
    simpa using hall
  simpa [holdsAllB, clause_eval_eq'] using hlist

/-- **The interface.**  A kernel-accepted certificate for this clause list makes the `CNF`
built from it unsatisfiable.  No hypothesis about the certificate survives. -/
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
        holds_of_eval' he
      rw [hb'] at hb
      exact absurd hb (by simp)
  exact hev

end LeapsInBounds.Proofs.Rup.Resolve
