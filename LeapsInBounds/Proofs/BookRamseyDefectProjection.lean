module
public import LeapsInBounds.Proofs.BookRamseyDefectPropagate

@[expose] public section
namespace LeapsInBounds.Proofs.DoubleProjection
open LeapsInBounds.Proofs.IncidenceCuts

/-- The two anchor positions precede three pairs of empty masks and two
triples of contacts. Only incidences with both endpoints in these cells
are needed. The other eight high vertices are never labelled. -/
def index (i j : Nat) := 14 * min i j + max i j

def anchor (i j : Nat) : Bool :=
  if i == 0 then (2 ≤ j && j ≤ 5) || (8 ≤ j && j ≤ 10)
  else (4 ≤ j && j ≤ 7) || (11 ≤ j && j ≤ 13)

def forced (i j : Nat) : Bool :=
  (i < 2 && anchor i j) ||
  ((i == 6 || i == 7) && (j == 8 || j == 9)) ||
  ((i == 2 || i == 3) && (j == 11 || j == 13))

def forbidden (i j : Nat) : Bool :=
  i == j || (i < 2 && !anchor i j) || (8 ≤ i && j ≤ 10) || 11 ≤ i

def red (a i j : Nat) : Nat :=
  if a.testBit (index i j) || forced (min i j) (max i j) then 1 else 0

def possible (b i j : Nat) : Nat :=
  if b.testBit (index i j) || forbidden (min i j) (max i j) then 0 else 1

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def need (i : Nat) : Nat := if i ≥ 8 then 3 else if i == 4 || i == 5 then 2 else 1

def degree (i : Nat) : Nat := if i < 8 then 9 else 8

def low (i j : Nat) : Nat :=
  if (i == 0 && (j == 1 || j == 8 || j == 9 || j == 11 || j == 12)) ||
    (i == 1 && (j == 8 || j == 10 || j == 11 || j == 13)) then 1 else 0

def rowBad (b i : Nat) : Bool :=
  2 ≤ i && i < 14 && total (fun t => possible b i (t+2)) 6 < need i

def pairBad (a i j : Nat) : Bool :=
  i < j && j < 14 && 4 < 2*red a i j + low i j + total (fun t => red a i t * red a j t) 14

/-- Lower bound on (s−1)(s−2) for all completions in [l,u]. -/
def loss (l u : Nat) : Nat := if u == 0 then 2 else (l-1)*(l-2)

def floorAt (a b : Nat) (w : List Nat) (j : Nat) : Nat :=
  loss (w.map (fun i => red a i j)).sum (w.map (fun i => possible b i j)).sum

def inside (a : Nat) (w : List Nat) : Nat := (w.map fun i => (w.map (red a i)).sum).sum

def momentBad (a b : Nat) (w : List Nat) : Bool :=
  w.all (fun i => 2 ≤ i && i < 14) && decide w.Nodup &&
  4*w.length*(w.length-1)+44 <
    2*(w.map degree).sum + 2*inside a w + total (floorAt a b w) 14

/-- Interface between the graph lemmas and the finite propagation proof. -/
structure Laws (r : Nat → Bool) : Prop where
  row : ∀ {b} (i), rowBad b i = true → Cut r 0 b
  pair : ∀ {a} (i j), pairBad a i j = true → Cut r a 0
  many : ∀ {a b} (w), momentBad a b w = true → Cut r a b

end LeapsInBounds.Proofs.DoubleProjection
