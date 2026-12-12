module

public import LeapsInBounds.Proofs.RamseyReplay

@[expose] public section

/-!
# The seven low vertices of the 109-edge branch: the three low graphs

`BookRamseyMaxNine` reduces the maximum-degree-nine branch to four red edge counts and,
at 109 edges, proves that the seven degree-eight vertices carry internal degrees
`3,3,3,3,3,3,4`, that all twenty-one low–low codegrees equal two, and that the eighteen
high vertices attach to one, two or three low vertices with multiplicities `4,12,2`.

The preprint's Section 4.1 then fixes a labelling: the unique low vertex of internal
degree four is called `6`, its four low neighbours are `0,1,2,3`, and the remaining two
low vertices are `4,5`.  In that labelling the low graph is an eleven-edge graph on
`{0,…,6}` whose only freedom is the set of edges inside `{0,…,5}`; this module records
that freedom as fifteen booleans and classifies the result.

## What is proved

* `validCode` is the predicate of the *low* graph alone: row sums `3,3,3,3,3,3,4` and
  at most two common neighbours for every pair.
* `canonEdges` lists the three canonical low graphs (edge lists, so no bit arithmetic).
* `classify`: every fifteen-bit code satisfying `validCode` becomes one of the three
  canonical graphs after one of the forty-eight relabellings that fix `6` and preserve
  the cells `{0,1,2,3}` and `{4,5}`.

`classify` is checked by reflection: `all_hit` evaluates the predicate on all `2^15`
codes inside the kernel, and `mem_allCodes` turns a length-fifteen boolean list into a
member of that enumeration.  Nothing here is an axiom; the finite check is a `decide`.

The converse (each canonical graph is realisable, and two of the three survive the
attachment count) is a statement about the eighteen high vertices and is not proved
here: `MaskCerts`-style attachment coverage is the next layer.
-/

namespace LeapsInBounds.Proofs.SevenLowCodes

set_option maxRecDepth 400000
set_option maxHeartbeats 0

/-- The fifteen 2-subsets of `{0,…,5}`, lexicographically. -/
def pairs15 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

/-- `a * (a - 1) / 2` for `a ≤ 4`, written without division. -/
def tri (a : Nat) : Nat :=
  if a = 0 then 0 else if a = 1 then 0 else if a = 2 then 1 else if a = 3 then 3 else 6

def pairIndex (a b : Nat) : Nat := 5 * a - tri a + (b - a - 1)

def adj7 (code : List Bool) (i j : Nat) : Bool :=
  if i = j then false
  else if i = 6 then decide (j < 4)
  else if j = 6 then decide (i < 4)
  else code.getD (pairIndex (min i j) (max i j)) false

def deg7 (code : List Bool) (v : Nat) : Nat := (List.range 7).countP (fun u => adj7 code v u)

def codeg7 (code : List Bool) (i j : Nat) : Nat :=
  (List.range 7).countP (fun k => adj7 code i k && adj7 code j k)

def validCode (code : List Bool) : Bool :=
  (List.range 7).all (fun v => deg7 code v == (if v = 6 then 4 else 3)) &&
  (List.range 7).all (fun i => (List.range 7).all (fun j =>
    !(decide (i < j)) || decide (codeg7 code i j <= 2)))

def perms48 : List (List Nat) :=
[
[0,1,2,3,4,5,6],
  [0,1,2,3,5,4,6],
  [0,1,3,2,4,5,6],
  [0,1,3,2,5,4,6],
  [0,2,1,3,4,5,6],
  [0,2,1,3,5,4,6],
  [0,2,3,1,4,5,6],
  [0,2,3,1,5,4,6],
  [0,3,1,2,4,5,6],
  [0,3,1,2,5,4,6],
  [0,3,2,1,4,5,6],
  [0,3,2,1,5,4,6],
  [1,0,2,3,4,5,6],
  [1,0,2,3,5,4,6],
  [1,0,3,2,4,5,6],
  [1,0,3,2,5,4,6],
  [1,2,0,3,4,5,6],
  [1,2,0,3,5,4,6],
  [1,2,3,0,4,5,6],
  [1,2,3,0,5,4,6],
  [1,3,0,2,4,5,6],
  [1,3,0,2,5,4,6],
  [1,3,2,0,4,5,6],
  [1,3,2,0,5,4,6],
  [2,0,1,3,4,5,6],
  [2,0,1,3,5,4,6],
  [2,0,3,1,4,5,6],
  [2,0,3,1,5,4,6],
  [2,1,0,3,4,5,6],
  [2,1,0,3,5,4,6],
  [2,1,3,0,4,5,6],
  [2,1,3,0,5,4,6],
  [2,3,0,1,4,5,6],
  [2,3,0,1,5,4,6],
  [2,3,1,0,4,5,6],
  [2,3,1,0,5,4,6],
  [3,0,1,2,4,5,6],
  [3,0,1,2,5,4,6],
  [3,0,2,1,4,5,6],
  [3,0,2,1,5,4,6],
  [3,1,0,2,4,5,6],
  [3,1,0,2,5,4,6],
  [3,1,2,0,4,5,6],
  [3,1,2,0,5,4,6],
  [3,2,0,1,4,5,6],
  [3,2,0,1,5,4,6],
  [3,2,1,0,4,5,6],
  [3,2,1,0,5,4,6]
]

def allCodes : Nat → List (List Bool)
  | 0 => [[]]
  | (n + 1) => (allCodes n).flatMap (fun l => [false :: l, true :: l])

def canonEdges : List (List (Nat × Nat)) :=
  [[(0,4),(0,5),(0,6),(1,3),(1,5),(1,6),(2,3),(2,4),(2,6),(3,6),(4,5)],
   [(0,3),(0,5),(0,6),(1,2),(1,5),(1,6),(2,4),(2,6),(3,4),(3,6),(4,5)],
   [(0,1),(0,5),(0,6),(1,5),(1,6),(2,3),(2,4),(2,6),(3,4),(3,6),(4,5)]]

def canonAdj (k i j : Nat) : Bool :=
  i != j && (canonEdges.getD k []).contains (min i j, max i j)

def relabel (p : List Nat) (code : List Bool) (i j : Nat) : Bool :=
  adj7 code (p.getD i i) (p.getD j j)

def hitOne (k : Nat) (code : List Bool) : Bool :=
  perms48.any (fun p => (List.range 7).all (fun i => (List.range 7).all (fun j =>
    relabel p code i j == canonAdj k i j)))

def hit (code : List Bool) : Bool := hitOne 0 code || hitOne 1 code || hitOne 2 code

theorem all_hit : (allCodes 15).all (fun c => !(validCode c) || hit c) = true := by
  decide

theorem mem_allCodes (n : Nat) : ∀ l : List Bool, l.length = n → l ∈ allCodes n := by
  induction n with
  | zero =>
    intro l hl
    cases l with
    | nil => simp [allCodes]
    | cons b t => simp at hl
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons b t =>
      have ht : t.length = n := by simpa using hl
      have hmem := ih t ht
      cases b
      · simp only [allCodes, List.mem_flatMap]
        exact ⟨t, hmem, by simp⟩
      · simp only [allCodes, List.mem_flatMap]
        exact ⟨t, hmem, by simp⟩

theorem hitOne_spec (k : Nat) (code : List Bool) (h : hitOne k code = true) :
    ∃ p, p ∈ perms48 ∧ ∀ i, i < 7 → ∀ j, j < 7 → relabel p code i j = canonAdj k i j := by
  unfold hitOne at h
  obtain ⟨p, hp, hpk⟩ := List.any_eq_true.mp h
  refine ⟨p, hp, ?_⟩
  intro i hi j hj
  have h1 := List.all_eq_true.mp hpk i (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  exact beq_iff_eq.mp h2

theorem classify (code : List Bool) (hlen : code.length = 15) (hv : validCode code = true) :
    ∃ (k : Nat) (p : List Nat), k < 3 ∧ p ∈ perms48 ∧
      ∀ i, i < 7 → ∀ j, j < 7 → relabel p code i j = canonAdj k i j := by
  have hmem := mem_allCodes 15 code hlen
  have hall := List.all_eq_true.mp all_hit code hmem
  have hc' : hit code = true := by
    simpa only [hv, Bool.not_true, Bool.false_or] using hall
  unfold hit at hc'
  have h1 : ((hitOne 0 code || hitOne 1 code) = true) ∨ (hitOne 2 code = true) :=
    (Bool.or_eq_true _ _).mp hc'
  rcases h1 with h1 | h1
  · have h2 : (hitOne 0 code = true) ∨ (hitOne 1 code = true) :=
      (Bool.or_eq_true _ _).mp h1
    rcases h2 with h2 | h2
    · obtain ⟨p, hp, hspec⟩ := hitOne_spec 0 code h2
      exact ⟨0, p, by decide, hp, hspec⟩
    · obtain ⟨p, hp, hspec⟩ := hitOne_spec 1 code h2
      exact ⟨1, p, by decide, hp, hspec⟩
  · obtain ⟨p, hp, hspec⟩ := hitOne_spec 2 code h1
    exact ⟨2, p, by decide, hp, hspec⟩


end LeapsInBounds.Proofs.SevenLowCodes
