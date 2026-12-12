module

public import LeapsInBounds.Proofs.RupClause

@[expose] public section

/-!
# The formula the certifier solved, built again in Lean

The archived `linear/general.cnf` of each normalised attachment cell was produced by
`exact/seven.py:case_formula(masks, groups, full = False)`.  To attach the kernel replay to
the combinatorics, the formula itself has to be built again inside Lean, clause for clause
and variable for variable — otherwise "the certificate refutes the formula" says nothing
about the graph it came from.

This module is a transcription of that generator.  Everything is a plain structural
recursion over `List`, so the kernel can evaluate it: no `Nat.land`, no `Nat.shiftRight`, no
`Array`, and no `HashMap`.  Masks are carried as `List Bool` with bit `i` at position `i`,
which removes the bit arithmetic from the definition instead of asking the kernel to reduce
it.

## What the generator does

For a low graph with vertex masks `masks` and eighteen outside vertices partitioned into the
groups `groups`, the formula has one variable per pair of outside vertices, `variable i j`
for `i < j`, numbered in lexicographic order of the pairs, and then:

* for every outside vertex `z`, the red degree of `z` inside the outside set equals
  `9 - |group(z)|`.  This is `equal`, i.e. an at-most constraint on the edges and an at-most
  constraint on their negations;
* for every outside vertex `z` and every low vertex `i < 6`, the number of outside red edges
  between `z` and the outside red neighbours of `i` equals `3 - [z ~ i] - |N(i) ∩ group(z)|`;
  for `i = 6`, the same quantity is only bounded above;
* the helper variables are those of the forward sequential counter of
  `exact/general.py:at_most`, allocated in the order the constraints ask for them.

`caseCompare` is the tool for checking the transcription: it returns the index of the first
clause that differs from the archived list, or the length when the lists agree, so a
mismatch is reported as a number rather than as a failed `decide`.
-/

namespace LeapsInBounds.Proofs.SevenLow.CaseCNF

open Std.Sat
open LeapsInBounds.Proofs.Rup

/-! ### Literals -/

/-- Negate a literal. -/
def neg (l : Lit) : Lit := (l.1, !l.2)

def litEq (a b : Lit) : Bool := a.1 == b.1 && a.2 == b.2

def memLit (l : Lit) (c : Clause) : Bool := c.any (fun x => litEq x l)

/-- First-occurrence de-duplication, matching Python's `tuple(dict.fromkeys(...))`. -/
def dedup : Clause → Clause
  | [] => []
  | l :: ls =>
    let rest := dedup ls
    if memLit l rest then rest else l :: rest

/-! ### The state: variables handed out, clauses collected newest first -/

/-! The state carries a third field, the assignment the auxiliary variables are given.  It
never influences the clause list or the variable count — `caseBuildWith` is the only reader —
so the formula this module describes is unchanged; the field is what lets
`SevenLowAssign` produce a model of it instead of only its clauses.  A default keeps every
existing construction `{ nv := …, acc := … }` valid. -/
structure St where
  nv : Nat
  acc : List Clause
  md : Nat → Bool := fun _ => false

/-- Point update of an assignment. -/
def upd (f : Nat → Bool) (v : Nat) (x : Bool) : Nat → Bool := fun w => if w = v then x else f w

/-- Add one clause. -/
def emit (st : St) (c : Clause) : St := { st with acc := dedup c :: st.acc }

/-- Look up a counter entry. -/
def look : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, v) :: t, j => if k = j then some v else look t j

/-! ### The forward sequential counter, `exact/general.py:at_most` -/

/-- The conflict clause against the previous row: if `q[prev,j]` was already set, then the
`j`-th counter of this row cannot be unset.  Emitted first, so it is the bottom of the row's
three clauses. -/
def stepConflict (st : St) (prev : List (Nat × Nat)) (v j : Nat) : St :=
  match look prev j with
  | some p => emit st [(p, false), (v, true)]
  | none => st

/-- The two propagation clauses of a row entry: `l → q[i,j]` at `j = 1`, and
`l ∧ q[prev,j-1] → q[i,j]` above it. -/
def stepProp (st : St) (l : Lit) (prev : List (Nat × Nat)) (v j : Nat) : St :=
  if j = 1 then emit st [neg l, (v, true)]
  else match look prev (j - 1) with
       | some p => emit st [neg l, (p, false), (v, true)]
       | none => emit st [neg l, (v, true)]

/-- One step of a row: allocate `q[i,j]`, then emit the conflict clause against the previous
row and the two propagation clauses.  Split out of `rowFrom` so that the Sinz argument is a
statement about one step, and split further into `stepConflict`/`stepProp` so that each of the
three clauses is checked on its own. -/
def rowStep (st : St) (l : Lit) (prev : List (Nat × Nat)) (s j : Nat) : Nat × St :=
  let v := st.nv + 1
  let st0 : St := { st with nv := v, md := upd st.md v (decide (j ≤ s)) }
  (v, stepProp (stepConflict st0 prev v j) l prev v j)

def rowFrom (st : St) (l : Lit) (prev : List (Nat × Nat)) (s : Nat) :
    Nat → Nat → List (Nat × Nat) × St
  | 0, _ => ([], st)
  | f + 1, K =>
    let r := rowStep st l prev s (K - f)
    let rest := rowFrom r.2 l prev s f K
    ((K - f, r.1) :: rest.1, rest.2)

def row (st : St) (l : Lit) (K : Nat) (prev : List (Nat × Nat)) (s : Nat) :
    List (Nat × Nat) × St :=
  rowFrom st l prev s K K

/-- The over-limit clause of one literal: once the previous row already holds `cap` of the
literals, this one cannot.  Emitted before the row starts, so it sits below the row's own
clauses. -/
def stepCap (st : St) (l : Lit) (prev : List (Nat × Nat)) (cap : Nat) : St :=
  match look prev cap with
  | some p => emit st [neg l, (p, false)]
  | none => st

/-- The number of literals seen so far that hold, after `l`. -/
def nextCount (st : St) (l : Lit) (s : Nat) : Nat :=
  s + (if st.md l.1 == l.2 then 1 else 0)

/-- The row one literal contributes: the `i`-th literal gets `min i cap` counter entries. -/
def stepRow (st : St) (l : Lit) (prev : List (Nat × Nat)) (cap i s : Nat) :
    List (Nat × Nat) × St :=
  row (stepCap st l prev cap) l (min i cap) prev (nextCount st l s)

/-- The counter loop, one iteration per input literal.  `s` is the number of literals among
the ones already seen that hold, so the row below sees `nextCount st l s`. -/
def atMostGo (st : St) (lits : List Lit) (cap i : Nat) (prev : List (Nat × Nat)) (s : Nat) :
    St :=
  match lits with
  | [] => st
  | l :: rest =>
    match rest with
    | [] => stepCap st l prev cap
    | _ => atMostGo (stepRow st l prev cap i s).2 rest cap (i + 1)
             (stepRow st l prev cap i s).1 (nextCount st l s)

/-- One step of the loop, with everything named. -/
theorem atMostGo_cons_cons (st : St) (l r : Lit) (rs : List Lit) (cap i : Nat)
    (prev : List (Nat × Nat)) (s : Nat) :
    atMostGo st (l :: r :: rs) cap i prev s =
      atMostGo (stepRow st l prev cap i s).2 (r :: rs) cap (i + 1)
        (stepRow st l prev cap i s).1 (nextCount st l s) := rfl

/-- The last literal of the loop emits only the over-limit clause. -/
theorem atMostGo_cons_nil (st : St) (l : Lit) (cap i : Nat) (prev : List (Nat × Nat))
    (s : Nat) : atMostGo st [l] cap i prev s = stepCap st l prev cap := rfl

/-- At most `cap` of `lits` hold. -/
def atMost (st : St) (lits : List Lit) (cap : Nat) : St :=
  if cap ≥ lits.length then st
  else if cap = 0 then lits.foldl (fun s l => emit s [neg l]) st
  else atMostGo st lits cap 1 [] 0

/-- `upper`: a negative bound is the empty clause, otherwise an at-most constraint. -/
def upperC (st : St) (terms : List Lit) (bound : Int) : St :=
  if bound < 0 then emit st [] else atMost st terms bound.toNat

/-- Exactly `count` of `terms` hold. -/
def equalC (st : St) (terms : List Lit) (count : Int) : St :=
  let st := upperC st terms count
  upperC st (terms.map neg) ((terms.length : Int) - count)

/-! ### The formula -/

/-- Position of the pair `{i,j}` in the lexicographic list of pairs of `{0,…,n-1}`. -/
def pairIndex (n i j : Nat) : Nat :=
  (List.range (min i j)).foldl (fun s t => s + (n - 1 - t)) 0 + (max i j - min i j - 1)

/-- The variable of the outside edge `{i,j}`, one-based. -/
def pairId (n i j : Nat) : Nat := 1 + pairIndex n i j

def popcount (b : List Bool) : Nat := (b.filter id).length

/-- One constraint of a cell: the literals it counts, the bound, and whether it is an
equality (both directions) or only an upper bound. -/
abbrev Cons := List Lit × Int × Bool

/-- The eight constraints attached to one outside vertex: its red degree inside the outside
set, and, for each low vertex, the number of its red neighbours inside the vertex's own
group. -/
def groupCons (masks groups : List (List Bool)) (z : Nat) : List Cons :=
  let gz := groups.getD z []
  let n := groups.length
  let others := (List.range n).filter (fun w => w != z)
  ((others.map (fun w => (pairId n z w, true))),
      (9 : Int) - ((popcount gz : Nat) : Int), true)
    :: (List.range 7).map (fun i =>
        let terms := (others.filter (fun w => (groups.getD w []).getD i false)).map
          (fun w => (pairId n z w, true))
        let remaining : Int := (3 : Int) - (if gz.getD i false then 1 else 0)
          - ((popcount ((masks.getD i []).zipWith (fun a b => a && b) gz) : Nat) : Int)
        (terms, remaining, decide (i < 6)))

/-- Apply one constraint: an equality is an upper bound on the literals and an upper bound on
their negations. -/
def applyCons (st : St) (c : Cons) : St :=
  if c.2.2 then equalC st c.1 c.2.1 else upperC st c.1 c.2.1

/-- The two constraint families for one outside vertex. -/
def groupStep (masks groups : List (List Bool)) (z : Nat) (st : St) : St :=
  (groupCons masks groups z).foldl applyCons st

/-- The state the builder starts from: the `153` pair variables allocated, no clause yet, and
the assignment of the pair variables the graph supplied. -/
def initSt (groups : List (List Bool)) (p : Nat → Bool) : St :=
  { nv := groups.length * (groups.length - 1) / 2, acc := [], md := p }

/-- The variable count, the clause list in clause order, and the assignment the auxiliary
variables were given.  This is the builder `SevenLowAssign` reasons about: the first two
components are the formula, the third is the model. -/
def caseBuildWith (masks groups : List (List Bool)) (p : Nat → Bool) :
    Nat × List Clause × (Nat → Bool) :=
  let st := (List.range groups.length).foldl (fun st z => groupStep masks groups z st)
    (initSt groups p)
  (st.nv, st.acc.reverse, st.md)

/-- The variable count together with the clause list, in clause order — the first two
components of `caseBuildWith`, so that the formula and the model are read off the same
computation. -/
def caseBuild (masks groups : List (List Bool)) : Nat × List Clause :=
  let r := caseBuildWith masks groups (fun _ => false)
  (r.1, r.2.1)

/-- The clauses `caseBuild` collects, converted from one-based DIMACS ids to the zero-based
indices the rest of this development uses (`Clause` stores `(v, true)` for the literal that
DIMACS writes as `v + 1`).  The conversion is at the very end on purpose: inside the
generator every id is the number the DIMACS header counts, so the transcription can be read
against `exact/seven.py` line by line. -/
def shift (c : Clause) : Clause := c.map (fun l => (l.1 - 1, l.2))

/-- The formula's clauses, in the generator's order. -/
def caseCNFList (masks groups : List (List Bool)) : List Clause :=
  (caseBuild masks groups).2.map shift

/-- The formula's variable count, as the DIMACS header would print it. -/
def caseNVars (masks groups : List (List Bool)) : Nat :=
  (caseBuild masks groups).1

/-! ### Comparing against an archived clause list -/

/-- Two literal lists are the same clause: same length, and the same literal at every
position.  (`Clause` is `List Lit`, and `BEq` on it would compare the constructors, which
is the same thing, but this spelling keeps the reason visible.) -/
def clauseEq (a b : Clause) : Bool :=
  a.length == b.length && (a.zip b).all (fun p => litEq p.1 p.2)

/-- Index of the first clause of `a` that differs from the clause of `b` at that position,
or `min a.length b.length` when one list runs out first. -/
def firstDiff : List Clause → List Clause → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if clauseEq a b then 1 + firstDiff as bs else 0

/-- `caseCompare ms gs cs` is the index of the first clause of `caseCNFList ms gs` that
differs from `cs`, or `cs.length` when the two agree on every position.

One pass, with the formula built once: an earlier version rebuilt `caseCNFList ms gs` inside
the lookup of every position, which is quadratic in the clause count and made the tool
useless on a formula of ten thousand clauses.  A mismatch is reported as a number rather than
as a failed `decide`, so the transcription can be debugged against the archive. -/
def caseCompare (masks groups : List (List Bool)) (cs : List Clause) : Nat :=
  firstDiff (caseCNFList masks groups) cs

/-- Bits to the `Nat` the attachment layer carries, bit `i` at position `i`. -/
def toNat (b : List Bool) : Nat :=
  b.foldl (fun s x => if x then 2 * s + 1 else 2 * s) 0

/-- The seven-bit vertex mask of an attachment `g`: position `i` says `i ∈ g`.  This is the
direction the attachment layer needs, since `SevenLowAttachments` carries neighbourhoods
as vertex lists and the formula builder wants bit vectors. -/
def maskOf (g : List Nat) : List Bool := (List.range 7).map (fun i => g.contains i)

end LeapsInBounds.Proofs.SevenLow.CaseCNF
