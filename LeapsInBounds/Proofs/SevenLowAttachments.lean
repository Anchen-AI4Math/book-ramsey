module

public import LeapsInBounds.Proofs.SevenLowRelabel

@[expose] public section

/-!
# The nineteen attachment cells, as literal data

`BookRamseyMaxNine` leaves the 109-edge branch with seven low vertices carrying internal
degrees `3,3,3,3,3,3,4`, and eighteen high vertices attached to one, two or three of
them with multiplicities `4,12,2`.  Once the low graph and the two triple attachments are
fixed, the rest of the attachment multiset is *forced*: writing `c(i,j)` for the number
of common low neighbours of `i` and `j`,

    doubles(i,j) = 2 - c(i,j) - [i,j inside x] - [i,j inside y]

because `i` and `j` already have `c(i,j)` common high neighbours and each of the two
triples `x`, `y` contributes one more; the red degree ceiling leaves exactly two common
neighbours to split, so this is a residual, and the four single attachments are forced in
turn by

    singles(i) = 8 - |N_L(i)| - (#groups through i).

That equation is `feasible` below, stated over `Int` so that infeasibility appears as a
negative entry instead of being silently truncated.

The data of this module is the complete answer to the finite question that follows: of the
`3 × 630` pairs (low graph, unordered pair of triples), exactly seventy satisfy
`feasible`, they are distributed over nineteen cells, and the third canonical low graph
contributes none at all.  `witnesses` records, for each of the seventy, which cell it
belongs to and which of the forty-eight relabellings carries it there, so the cover is
witnessed by data rather than merely counted.

## What is proved

* `feasibleList_length` — seventy feasible attachment multisets in total.
* `feasibleList_eq` — the list computed from `feasible` alone is exactly the witness
  list, so no feasible multiset is missing from the table.
* `third_low_graph_empty` — the third canonical low graph admits no attachment design at
  all: the case the preprint rules out by counting rather than by SAT.
* `witness_ok` — every witness relabelling is a member of `perms48` carrying the low graph
  and both triples onto its cell, and every cell is used.
-/

namespace LeapsInBounds.Proofs.SevenLowAttachments

open LeapsInBounds.Proofs.SevenLowCodes

set_option maxRecDepth 100000

/-- A low graph, as a list of edges. -/
abbrev LowGraph := List (Nat × Nat)

/-- An attachment: the set of low vertices one high vertex is joined to. -/
abbrev Group := List Nat

/-- A witness for one feasible attachment multiset: the low graph, the two triples, the
cell they belong to, and the relabelling. -/
structure Wit where
  graph : Nat
  x : Group
  y : Group
  cell : Nat
  perm : List Nat
  deriving BEq

/-- Insert an edge into a sorted edge list. -/
def insEdge (e : Nat × Nat) : LowGraph → LowGraph
  | [] => [e]
  | f :: fs =>
    if e.1 < f.1 || (e.1 == f.1 && e.2 < f.2) then e :: f :: fs else f :: insEdge e fs

/-- Sort an edge list, so that two graphs can be compared syntactically. -/
def sortEdges : LowGraph → LowGraph
  | [] => []
  | e :: es => insEdge e (sortEdges es)

/-- Read a low graph through a relabelling. -/
def relabelEdges (p : List Nat) (e : LowGraph) : LowGraph :=
  sortEdges (e.map (fun ij =>
    let a := p.getD ij.1 ij.1
    let b := p.getD ij.2 ij.2
    (min a b, max a b)))

/-- Compare two attachment sets without regard to order. -/
def sameGroup (a b : Group) : Bool :=
  a.all (fun v => b.contains v) && b.all (fun v => a.contains v)

/-- Compare two attachment multisets without regard to order. -/
def sameGroups (a b : List Group) : Bool :=
  a.all (fun g => b.any (sameGroup g)) && a.length == b.length &&
  b.all (fun g => a.any (sameGroup g))

/-- The twenty-one low pairs, lexicographically. -/
def pairs21 : List (Nat × Nat) :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (1,5), (1,6), (2,3), (2,4), (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]


/-- The three canonical low graphs, in the order used by the archive. -/
def lowGraphs : List LowGraph :=
  [
    [(0,1),(0,2),(0,6),(1,4),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5)],
    [(0,1),(0,4),(0,6),(1,4),(1,6),(2,3),(2,5),(2,6),(3,5),(3,6),(4,5)],
    [(0,1),(0,4),(0,6),(1,5),(1,6),(2,3),(2,4),(2,6),(3,5),(3,6),(4,5)]
  ]

/-- The seven low-neighbourhoods of each canonical low graph. -/
def lowMasks : List (List Group) :=
  [
    [[1,2,6], [0,4,6], [0,5,6], [4,5,6], [1,3,5], [2,3,4], [0,1,2,3]],
    [[1,4,6], [0,4,6], [3,5,6], [2,5,6], [0,1,5], [2,3,4], [0,1,2,3]],
    [[1,4,6], [0,5,6], [3,4,6], [2,5,6], [0,2,5], [1,3,4], [0,1,2,3]]
  ]

/-- Common low neighbours of `i` and `j`. -/
def codeg (ms : List Group) (i j : Nat) : Nat :=
  (ms.getD i []).countP (fun x => (ms.getD j []).contains x)

/-- The residual equation: two common neighbours minus the two triples' contributions. -/
def residue (ms : List Group) (x y : Group) : List Int :=
  pairs21.map (fun p =>
    2 - ((codeg ms p.1 p.2 : Nat) : Int)
      - (if x.contains p.1 && x.contains p.2 then 1 else 0)
      - (if y.contains p.1 && y.contains p.2 then 1 else 0))

/-- How many of the given groups pass through vertex `i`. -/
def through (gs : List Group) (i : Nat) : Nat := gs.countP (fun g => g.contains i)

/-- The four single attachments, forced once the two triples and the twelve doubles are
known. -/
def singleRow (ms : List Group) (gs : List Group) : List Int :=
  (List.range 7).map (fun i =>
    8 - (((ms.getD i []).length : Nat) : Int) - ((through gs i : Nat) : Int))

/-- The attachment multiset determined by two triples, or `none` when the residual
equation or the single-attachment equation is violated. -/
def groupsOf (ms : List Group) (x y : Group) : Option (List Group) :=
  let res := residue ms x y
  if res.any (fun r => r < 0) || res.sum != 12 then none
  else
    let gs := x :: y :: (pairs21.zip res).flatMap
      (fun pr => List.replicate pr.2.toNat [pr.1.1, pr.1.2])
    let sing := singleRow ms gs
    if sing.any (fun r => r < 0) || sing.sum != 4 then none
    else some (gs ++ (List.range 7).flatMap
      (fun i => List.replicate (sing.getD i 0).toNat [i]))

/-- Is the pair of triples compatible with this low graph? -/
def feasible (ms : List Group) (x y : Group) : Bool := (groupsOf ms x y).isSome

/-- The thirty-five low triples, as vertex lists, lexicographically. -/
def triples : List Group :=
  (List.range 7).flatMap (fun i => (List.range 7).flatMap (fun j => (List.range 7).flatMap
    (fun k => if i < j && j < k then [[i, j, k]] else [])))

/-- The six hundred and thirty unordered pairs of triples, with repetition, in the
lexicographic order of `triples`. -/
def triplePairs : List (Group × Group) :=
  (List.range 35).flatMap (fun a => (List.range 35).filterMap (fun b =>
    if a <= b then some (triples.getD a [], triples.getD b []) else none))

/-- Which canonical low graph each cell belongs to. -/
def cellGraph : List Nat :=
  [0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1]

/-- The nineteen cells' low graphs. -/
def cellEdges : List LowGraph :=
  [
    [(0,1),(0,2),(0,6),(1,4),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5)],
    [(0,1),(0,2),(0,6),(1,4),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5)],
    [(0,1),(0,2),(0,6),(1,4),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5)],
    [(0,1),(0,2),(0,6),(1,4),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5)],
    [(0,1),(0,2),(0,6),(1,4),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5)],
    [(0,1),(0,2),(0,6),(1,4),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5)],
    [(0,1),(0,2),(0,6),(1,4),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5)],
    [(0,1),(0,2),(0,6),(1,4),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5)],
    [(0,1),(0,2),(0,6),(1,4),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5)],
    [(0,1),(0,2),(0,6),(1,4),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5)],
    [(0,1),(0,2),(0,6),(1,4),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5)],
    [(0,1),(0,4),(0,6),(1,4),(1,6),(2,3),(2,5),(2,6),(3,5),(3,6),(4,5)],
    [(0,1),(0,4),(0,6),(1,4),(1,6),(2,3),(2,5),(2,6),(3,5),(3,6),(4,5)],
    [(0,1),(0,4),(0,6),(1,4),(1,6),(2,3),(2,5),(2,6),(3,5),(3,6),(4,5)],
    [(0,1),(0,4),(0,6),(1,4),(1,6),(2,3),(2,5),(2,6),(3,5),(3,6),(4,5)],
    [(0,1),(0,4),(0,6),(1,4),(1,6),(2,3),(2,5),(2,6),(3,5),(3,6),(4,5)],
    [(0,1),(0,4),(0,6),(1,4),(1,6),(2,3),(2,5),(2,6),(3,5),(3,6),(4,5)],
    [(0,1),(0,4),(0,6),(1,4),(1,6),(2,3),(2,5),(2,6),(3,5),(3,6),(4,5)],
    [(0,1),(0,4),(0,6),(1,4),(1,6),(2,3),(2,5),(2,6),(3,5),(3,6),(4,5)]
  ]

/-- The nineteen cells' attachment multisets, eighteen groups each. -/
def cellGroups : List (List Group) :=
  [
    [[0], [0], [1], [2], [0,3], [1,4], [0,1,4], [2,4], [3,4], [1,5], [2,5], [0,2,5], [3,5], [4,5], [1,6], [2,6], [3,6], [3,6]],
    [[0], [0], [1], [0,2], [3], [1,4], [0,1,4], [2,4], [3,4], [1,5], [2,5], [2,5], [0,3,5], [4,5], [1,6], [2,6], [3,6], [3,6]],
    [[0], [1], [1], [0,2], [0,3], [4], [0,1,4], [2,4], [3,4], [0,5], [2,5], [2,5], [3,5], [1,4,5], [1,6], [2,6], [3,6], [3,6]],
    [[0], [1], [2], [0,2], [0,3], [4], [1,4], [0,1,4], [3,4], [0,5], [1,5], [2,5], [3,5], [2,4,5], [1,6], [2,6], [3,6], [3,6]],
    [[0], [1], [0,2], [3], [0,3], [4], [1,4], [0,1,4], [2,4], [0,5], [1,5], [2,5], [2,5], [3,4,5], [1,6], [2,6], [3,6], [3,6]],
    [[0], [0], [1], [2], [0,3], [1,4], [1,4], [0,2,4], [3,4], [0,1,5], [2,5], [2,5], [3,5], [4,5], [1,6], [2,6], [3,6], [3,6]],
    [[0], [0], [0,1], [2], [3], [1,4], [1,4], [0,2,4], [3,4], [1,5], [2,5], [2,5], [0,3,5], [4,5], [1,6], [2,6], [3,6], [3,6]],
    [[0], [1], [0,1], [2], [0,3], [4], [1,4], [0,2,4], [3,4], [0,5], [2,5], [2,5], [3,5], [1,4,5], [1,6], [2,6], [3,6], [3,6]],
    [[0], [0,1], [2], [3], [0,3], [4], [1,4], [1,4], [0,2,4], [0,5], [1,5], [2,5], [2,5], [3,4,5], [1,6], [2,6], [3,6], [3,6]],
    [[0], [1], [0,1], [0,2], [3], [4], [1,4], [2,4], [0,3,4], [0,5], [2,5], [2,5], [3,5], [1,4,5], [1,6], [2,6], [3,6], [3,6]],
    [[0], [0,1], [2], [0,2], [3], [4], [1,4], [1,4], [0,3,4], [0,5], [1,5], [2,5], [3,5], [2,4,5], [1,6], [2,6], [3,6], [3,6]],
    [[0], [1], [2], [2], [0,3], [1,3], [1,4], [0,2,4], [3,4], [0,5], [1,2,5], [3,5], [4,5], [4,5], [0,6], [1,6], [2,6], [3,6]],
    [[0], [1], [2], [1,2], [3], [0,3], [1,4], [0,2,4], [3,4], [0,5], [2,5], [1,3,5], [4,5], [4,5], [0,6], [1,6], [2,6], [3,6]],
    [[0], [1], [2], [1,2], [0,3], [1,3], [4], [0,2,4], [3,4], [0,5], [2,5], [3,5], [4,5], [1,4,5], [0,6], [1,6], [2,6], [3,6]],
    [[0], [2], [1,2], [3], [0,3], [1,3], [4], [1,4], [0,2,4], [0,5], [1,5], [2,5], [4,5], [3,4,5], [0,6], [1,6], [2,6], [3,6]],
    [[0], [1], [0,2], [1,2], [0,3], [1,3], [4], [2,4], [3,4], [5], [2,5], [3,5], [0,4,5], [1,4,5], [0,6], [1,6], [2,6], [3,6]],
    [[0], [2], [0,2], [1,2], [0,3], [1,3], [4], [1,4], [3,4], [5], [1,5], [3,5], [0,4,5], [2,4,5], [0,6], [1,6], [2,6], [3,6]],
    [[0], [0], [2], [1,2], [0,3], [1,3], [1,4], [2,4], [3,4], [1,5], [2,5], [3,5], [4,5], [0,4,5], [6], [1,6], [0,2,6], [3,6]],
    [[0], [1], [2], [0,2], [0,3], [1,3], [1,4], [2,4], [3,4], [1,5], [2,5], [3,5], [4,5], [0,4,5], [6], [0,6], [1,2,6], [3,6]]
  ]

/-- How many attachment multisets each cell stands for. -/
def cellWeight : List Nat :=
  [1,2,2,2,2,1,2,2,2,2,2,8,4,8,8,2,4,8,8]

/-- One witness per feasible attachment multiset. -/
def witnesses : List Wit :=
  [
    ⟨0, [0,1,4], [0,2,5], 0, [0,1,2,3,4,5,6]⟩,
    ⟨0, [0,1,4], [0,3,5], 1, [0,1,2,3,4,5,6]⟩,
    ⟨0, [0,1,4], [1,4,5], 2, [0,1,2,3,4,5,6]⟩,
    ⟨0, [0,1,4], [2,4,5], 3, [0,1,2,3,4,5,6]⟩,
    ⟨0, [0,1,4], [3,4,5], 4, [0,1,2,3,4,5,6]⟩,
    ⟨0, [0,1,5], [0,2,4], 5, [0,1,2,3,4,5,6]⟩,
    ⟨0, [0,1,5], [0,3,4], 6, [0,2,1,3,5,4,6]⟩,
    ⟨0, [0,1,5], [2,4,5], 7, [0,2,1,3,5,4,6]⟩,
    ⟨0, [0,1,5], [3,4,5], 8, [0,2,1,3,5,4,6]⟩,
    ⟨0, [0,2,4], [0,3,5], 6, [0,1,2,3,4,5,6]⟩,
    ⟨0, [0,2,4], [1,4,5], 7, [0,1,2,3,4,5,6]⟩,
    ⟨0, [0,2,4], [3,4,5], 8, [0,1,2,3,4,5,6]⟩,
    ⟨0, [0,2,5], [0,3,4], 1, [0,2,1,3,5,4,6]⟩,
    ⟨0, [0,2,5], [1,4,5], 3, [0,2,1,3,5,4,6]⟩,
    ⟨0, [0,2,5], [2,4,5], 2, [0,2,1,3,5,4,6]⟩,
    ⟨0, [0,2,5], [3,4,5], 4, [0,2,1,3,5,4,6]⟩,
    ⟨0, [0,3,4], [1,4,5], 9, [0,1,2,3,4,5,6]⟩,
    ⟨0, [0,3,4], [2,4,5], 10, [0,1,2,3,4,5,6]⟩,
    ⟨0, [0,3,5], [1,4,5], 10, [0,2,1,3,5,4,6]⟩,
    ⟨0, [0,3,5], [2,4,5], 9, [0,2,1,3,5,4,6]⟩,
    ⟨1, [0,2,4], [0,3,5], 11, [2,3,1,0,5,4,6]⟩,
    ⟨1, [0,2,4], [1,2,5], 11, [0,1,2,3,4,5,6]⟩,
    ⟨1, [0,2,4], [1,3,5], 12, [0,1,2,3,4,5,6]⟩,
    ⟨1, [0,2,4], [1,4,5], 13, [0,1,2,3,4,5,6]⟩,
    ⟨1, [0,2,4], [3,4,5], 14, [0,1,2,3,4,5,6]⟩,
    ⟨1, [0,2,5], [0,3,4], 11, [2,3,0,1,5,4,6]⟩,
    ⟨1, [0,2,5], [1,2,4], 11, [1,0,2,3,4,5,6]⟩,
    ⟨1, [0,2,5], [1,3,4], 12, [1,0,3,2,4,5,6]⟩,
    ⟨1, [0,2,5], [1,4,5], 14, [2,3,0,1,5,4,6]⟩,
    ⟨1, [0,2,5], [3,4,5], 13, [2,3,0,1,5,4,6]⟩,
    ⟨1, [0,2,6], [0,4,5], 17, [0,1,2,3,4,5,6]⟩,
    ⟨1, [0,2,6], [1,4,5], 18, [1,0,2,3,4,5,6]⟩,
    ⟨1, [0,2,6], [2,4,5], 17, [2,3,0,1,5,4,6]⟩,
    ⟨1, [0,2,6], [3,4,5], 18, [2,3,1,0,5,4,6]⟩,
    ⟨1, [0,3,4], [1,2,5], 12, [0,1,3,2,4,5,6]⟩,
    ⟨1, [0,3,4], [1,3,5], 11, [0,1,3,2,4,5,6]⟩,
    ⟨1, [0,3,4], [1,4,5], 13, [0,1,3,2,4,5,6]⟩,
    ⟨1, [0,3,4], [2,4,5], 14, [0,1,3,2,4,5,6]⟩,
    ⟨1, [0,3,5], [1,2,4], 12, [1,0,2,3,4,5,6]⟩,
    ⟨1, [0,3,5], [1,3,4], 11, [1,0,3,2,4,5,6]⟩,
    ⟨1, [0,3,5], [1,4,5], 14, [2,3,1,0,5,4,6]⟩,
    ⟨1, [0,3,5], [2,4,5], 13, [2,3,1,0,5,4,6]⟩,
    ⟨1, [0,3,6], [0,4,5], 17, [0,1,3,2,4,5,6]⟩,
    ⟨1, [0,3,6], [1,4,5], 18, [1,0,3,2,4,5,6]⟩,
    ⟨1, [0,3,6], [2,4,5], 18, [2,3,0,1,5,4,6]⟩,
    ⟨1, [0,3,6], [3,4,5], 17, [2,3,1,0,5,4,6]⟩,
    ⟨1, [0,4,5], [1,2,4], 13, [1,0,2,3,4,5,6]⟩,
    ⟨1, [0,4,5], [1,2,5], 14, [3,2,0,1,5,4,6]⟩,
    ⟨1, [0,4,5], [1,2,6], 18, [0,1,2,3,4,5,6]⟩,
    ⟨1, [0,4,5], [1,3,4], 13, [1,0,3,2,4,5,6]⟩,
    ⟨1, [0,4,5], [1,3,5], 14, [3,2,1,0,5,4,6]⟩,
    ⟨1, [0,4,5], [1,3,6], 18, [0,1,3,2,4,5,6]⟩,
    ⟨1, [0,4,5], [1,4,5], 15, [0,1,2,3,4,5,6]⟩,
    ⟨1, [0,4,5], [2,4,5], 16, [0,1,2,3,4,5,6]⟩,
    ⟨1, [0,4,5], [3,4,5], 16, [0,1,3,2,4,5,6]⟩,
    ⟨1, [1,2,4], [1,3,5], 11, [3,2,1,0,5,4,6]⟩,
    ⟨1, [1,2,4], [3,4,5], 14, [1,0,2,3,4,5,6]⟩,
    ⟨1, [1,2,5], [1,3,4], 11, [3,2,0,1,5,4,6]⟩,
    ⟨1, [1,2,5], [3,4,5], 13, [3,2,0,1,5,4,6]⟩,
    ⟨1, [1,2,6], [1,4,5], 17, [1,0,2,3,4,5,6]⟩,
    ⟨1, [1,2,6], [2,4,5], 17, [3,2,0,1,5,4,6]⟩,
    ⟨1, [1,2,6], [3,4,5], 18, [3,2,1,0,5,4,6]⟩,
    ⟨1, [1,3,4], [2,4,5], 14, [1,0,3,2,4,5,6]⟩,
    ⟨1, [1,3,5], [2,4,5], 13, [3,2,1,0,5,4,6]⟩,
    ⟨1, [1,3,6], [1,4,5], 17, [1,0,3,2,4,5,6]⟩,
    ⟨1, [1,3,6], [2,4,5], 18, [3,2,0,1,5,4,6]⟩,
    ⟨1, [1,3,6], [3,4,5], 17, [3,2,1,0,5,4,6]⟩,
    ⟨1, [1,4,5], [2,4,5], 16, [1,0,2,3,4,5,6]⟩,
    ⟨1, [1,4,5], [3,4,5], 16, [1,0,3,2,4,5,6]⟩,
    ⟨1, [2,4,5], [3,4,5], 15, [2,3,0,1,5,4,6]⟩,
  ]


/-- The attachment multiset that the witness's two triples force. -/
def witGroups (w : Wit) : List Group :=
  (groupsOf (lowMasks.getD w.graph []) w.x w.y).getD []

/-- Push every attachment of a multiset through a relabelling. -/
def applyGroups (p : List Nat) (gs : List Group) : List Group :=
  gs.map (fun g => g.map (fun v => p.getD v v))

/-- The witness table is sound: each row names a cell below nineteen, a member of
`perms48`, and a relabelling carrying the low graph and the whole attachment multiset
onto that cell. -/
def witnessOk (w : Wit) : Bool :=
  w.cell < 19 && cellGraph.getD w.cell 9 == w.graph && perms48.contains w.perm &&
    relabelEdges w.perm (lowGraphs.getD w.graph []) == cellEdges.getD w.cell [] &&
    sameGroups (applyGroups w.perm (witGroups w)) (cellGroups.getD w.cell [])

/-- The list of feasible attachment multisets, computed from `feasible` alone. -/
def feasibleList : List (Nat × Group × Group) :=
  (List.range 3).flatMap (fun g =>
    triplePairs.filterMap (fun xy =>
      if feasible (lowMasks.getD g []) xy.1 xy.2 then some (g, xy.1, xy.2) else none))

/-- The table misses nothing: the set of feasible multisets is exactly the witness list. -/
theorem feasibleList_eq :
    feasibleList = witnesses.map (fun w => (w.graph, w.x, w.y)) := by
  decide

/-- Of the `3 × 630` candidates exactly 70 survive the residual equation. -/
theorem feasibleList_length : feasibleList.length = 70 := by
  decide

/-- The third canonical low graph admits no attachment design. -/
theorem third_low_graph_empty : (feasibleList.filter (fun t => t.1 == 2)).length = 0 := by
  decide

/-- Every witness is what it claims to be. -/
theorem witness_ok : witnesses.all witnessOk = true := by
  decide

/-- Every cell of the table is used by at least one witness. -/
theorem cell_used : (List.range 19).all (fun k => witnesses.any (fun w => w.cell == k)) = true := by
  decide

end LeapsInBounds.Proofs.SevenLowAttachments
