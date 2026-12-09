import RamseyLexIntervalCNF

open RamseyCNF Std.Sat

private def emit (tag : String) (index : Nat) (clauses : List (CNF.Clause Nat)) : IO Unit := do
  IO.println s!"p {tag} {index} {clauses.length}"
  for clause in clauses do
    let row := clause.map fun (v,pos) => if pos then (v : Int) else -(v : Int)
    IO.println (String.intercalate " " (row.map toString))

private def edge (u v : Nat) : Nat :=
  let lo := min u v
  let hi := max u v
  lo * (49-lo) / 2 + hi - lo

private def edges : List (Nat × Nat) :=
  (List.range 25).flatMap fun u => (List.range' (u+1) (24-u)).map fun v => (u,v)

private def image (swap : Bool) (shift : Nat) (reverse : Bool) (v : Nat) : Nat :=
  if swap && v == 1 then 2
  else if swap && v == 2 then 1
  else if 3 ≤ v && v ≤ 10 then
    3 + (shift + (if reverse then 8-(v-3) else v-3)) % 8
  else v

private def aux (n cap : Nat) : Nat :=
  (List.range n).foldl (fun sum pos => sum + min pos cap) 0

def main : IO Unit := do
  for n in List.range 9 do
    let pairs := (List.range n).map (fun i => (i+1, i+n+1))
    emit "small" n (lexClauses (fun i => 2*n+i+1) none pairs)
  let outside := edges.filter (fun p => 11 ≤ p.1)
  for ((u,v),i) in outside.zipIdx do
    let peers := (List.range' 1 24).filter (fun w => w != u && w != v)
    let pairs := peers.map (fun w => (edge u w, edge v w))
    emit "outside" i (lexClauses (·+301) none pairs)
  let mut i := 0
  for swap in [false,true] do
    for shift in List.range 8 do
      for reverse in [true,false] do
        let moves := (edges.filter (fun p => 0 < p.1 && 10 < p.2)).map fun (u,v) =>
          (edge u v, edge (image swap shift reverse u) (image swap shift reverse v))
        let pairs := moves.filter (fun (left,right) => left != right)
        emit "ring" i (lexClauses (·+301) none pairs)
        i := i + 1
  let bounds := [(1,4),(5,9),(10,12),(13,15),(16,20),(21,25)]
  for ((lo,hi),intervalIndex) in bounds.zipIdx do
    let upper := hi-1
    let lower := lo-1
    let base := 24
    let upperBit := fun j t => base + aux j upper + t
    let upperAllocated := if 24 ≤ upper then 0 else aux 24 upper
    let lowerBit := fun j t => base + upperAllocated + aux j (24-lower) + t
    let inputs : List (Literal Nat) := (List.range' 1 24).map (·,true)
    emit "interval" intervalIndex (intervalClauses upperBit lowerBit inputs lower upper)