module
public import LeapsInBounds.Proofs.BookRamseyDefectTrDigits
public meta import Lean

public section
namespace LeapsInBounds.Proofs.TriangleAdvice
open Lean Elab Command

/-! The 14 orbit proofs use 21 upper-triangular edge positions.
Store a small table of the original rule applications, then check each
instantiated rule and each propagation with the original predicates. -/
private meta def rules : Array String := #[
  "reject hn",
  "h.totalCut",
  "h.rowCut 6",
  "h.weightCut 0",
  "symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1])",
  "h.weightCut 2",
  "h.rowCut 5",
  "h.pairCut 5 6",
  "h.weightCut 1",
  "h.rowCut 4",
  "h.rowCut 2",
  "symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2])",
  "h.rowCut 3",
  "h.pairCut 4 6",
  "symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2])",
  "h.momentCut {3,4,5,6} {2} (1)",
  "symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2])",
  "h.momentCut {3,4,5} {2} (1)",
  "h.momentCut {2,3,4,6} ∅ (1)",
  "symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1])",
  "h.pairCut 2 6",
  "h.momentCut {2,5,6} {1} (1)",
  "h.pairCut 3 4",
  "symCut h.toModel st (![1,0,2,3,5,4,6]) (![1,0,2])",
  "symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2])",
  "h.momentCut {1,2,6} {1} (1)",
  "h.pairCut 3 6",
  "h.pairCut 4 5",
  "symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2])",
  "h.momentCut {3,4,6} {2} (1)",
  "h.rowCut 1",
  "h.momentCut {1,2,5} {1} (1)",
  "h.momentCut {2,4,6} {1} (1)",
  "h.momentCut {2,4,5,6} {1} (1)",
  "symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2])",
  "h.momentCut {2,3,4,5} ∅ (1)",
  "h.momentCut {1,3,4,6} ∅ (1)",
  "h.momentCut {4,5,6} {2} (1)",
  "symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2])",
  "h.pairCut 1 2",
  "h.momentCut {2,3,5,6} ∅ (1)",
  "h.momentCut {2,3,4} {0} (1)",
  "h.momentCut {1,2,3} {0} (1)",
  "h.momentCut {3,5,6} {2} (1)",
  "h.momentCut {4,5,6} {1,2} (1)",
  "h.colCut 2 0",
  "h.momentCut {1,3,5,6} ∅ (1)",
  "h.colCut 4 0",
  "h.momentCut {1,5,6} {1} (1)",
  "h.momentCut {0,2,4} {0} (1)",
  "h.colCut 3 0",
  "h.colCut 6 0",
  "symCut h.toModel st (![0,2,1,4,3,5,6]) (![0,1,2])",
  "h.momentCut {1,3,6} {0} (1)",
  "h.momentCut {0,4,5,6} ∅ (1)",
  "h.momentCut {1,3,4,5} ∅ (1)",
  "h.momentCut {0,1,6} {0} (1)",
  "symCut h.toModel st (![0,2,1,5,6,3,4]) (![1,0,2])",
  "symCut h.toModel st (![1,0,2,3,5,4,6]) (![0,1,2])",
  "symCut h.toModel st (![1,0,3,2,4,5,6]) (![0,2,1])",
  "h.momentCut {2,3,6} {0} (1)",
  "h.momentCut {0,2,6} {0} (1)",
  "h.momentCut {2,4,6} {0} (1)",
  "h.momentCut {1,2,3,6} ∅ (1)",
  "h.momentCut {1,2,4} {0} (1)",
  "h.colCut 3 2",
  "h.momentCut {2,4,5,6} ∅ (1)",
  "h.momentCut {1,2,6} {0} (1)",
  "h.colCut 6 1",
  "symCut h.toModel st (![3,1,5,0,4,2,6]) (![2,1,0])",
  "h.momentCut {0,4,6} {0} (1)",
  "h.pairCut 1 6",
  "h.colCut 2 1",
  "h.momentCut {2,4,5} {1} (1)",
  "h.momentCut {0,1,2,6} ∅ (1)",
  "h.colCut 1 1",
  "h.colCut 5 1",
  "symCut h.toModel st (![1,3,5,0,2,4,6]) (![1,2,0])",
  "h.momentCut {2,3,4,6} {0} (1)",
  "symCut h.toModel st (![0,5,6,3,4,1,2]) (![2,1,0])",
  "symCut h.toModel st (![1,0,3,2,5,4,6]) (![0,2,1])",
  "h.momentCut {3,4,5,6} ∅ (1)",
  "h.colCut 1 0",
  "h.momentCut {1,2,3,6} {0} (1)",
  "h.momentCut {1,2,4,6} ∅ (1)",
  "h.rowCut 0",
  "h.colCut 5 2",
  "h.colCut 6 2",
  "h.pairCut 3 5",
  "h.momentCut {0,3,4} {0} (1)",
  "h.momentCut {0,2,4,6} ∅ (1)",
  "h.momentCut {1,2,3,5} ∅ (1)",
  "h.momentCut {0,3,6} {0} (1)",
  "h.pairCut 0 1",
  "h.momentCut {0,1,3} {0} (1)",
  "h.momentCut {0,3,5} {2} (1)",
  "h.momentCut {1,3,5} {2} (1)",
  "h.momentCut {0,2,3} {0} (1)",
  "h.colCut 0 0",
  "h.momentCut {0,3,4,6} ∅ (1)",
  "h.momentCut {1,4,5,6} ∅ (1)",
  "h.momentCut {1,2,4} {1} (1)",
  "h.momentCut {0,2,3,4} ∅ (1)",
  "h.pairCut 1 3",
  "h.momentCut {4,5,6} ∅ (1)",
  "h.momentCut {1,3,6} {2} (1)",
  "h.momentCut {4,5} {1,2} (1)",
  "h.colCut 4 2",
  "h.pairCut 0 4",
  "h.pairCut 2 4",
  "h.momentCut {1,2,5,6} {1} (1)",
  "h.momentCut {0,1,4,6} ∅ (1)",
  "h.momentCut {0,1,6} {1} (1)",
  "h.momentCut {0,4,5} {2} (1)",
  "h.momentCut {3,4,6} {0,2} (1)",
  "symCut h.toModel st (![0,2,1,3,4,6,5]) (![0,1,2])",
  "symCut h.toModel st (![0,3,4,1,2,6,5]) (![0,2,1])",
  "h.momentCut {1,3,4} {0} (1)",
  "h.colCut 4 1",
  "symCut h.toModel st (![0,1,3,2,5,4,6]) (![0,2,1])",
  "h.momentCut {0,1,6} ∅ (1)",
  "h.momentCut {0,1,2} {0} (1)",
  "h.pairCut 1 5",
  "h.momentCut {1,2,3} {1} (1)",
  "h.momentCut {0,3,5,6} ∅ (1)",
  "h.pairCut 0 2",
  "h.pairCut 2 5",
  "symCut h.toModel st (![1,0,2,6,5,4,3]) (![1,0,2])",
  "h.momentCut {2,3,5} {2} (1)",
  "h.momentCut {0,2,4,5} ∅ (1)",
  "h.momentCut {0,4,6} {2} (1)",
  "h.momentCut {5,6} {1,2} (1)",
  "h.momentCut {1,3,5,6} {0} (1)",
  "h.momentCut {1,4,5,6} {1} (1)",
  "h.momentCut {1,2,6} {0,1} (1)",
  "h.momentCut {1,3,4} {2} (1)",
  "h.momentCut {0,3,6} {2} (1)",
  "h.momentCut {4,6} {1,2} (1)",
  "h.momentCut {1,2,5,6} ∅ (1)",
  "symCut h.toModel st (![3,0,4,1,5,2,6]) (![2,0,1])",
  "h.momentCut {1,3,6} {1} (1)",
  "h.momentCut {2,4,5} {2} (1)",
  "h.momentCut {0,2,3,6} ∅ (1)",
  "h.pairCut 2 3",
  "symCut h.toModel st (![1,0,2,5,6,4,3]) (![1,0,2])",
  "symCut h.toModel st (![1,0,2,6,5,3,4]) (![1,0,2])",
  "h.momentCut {0,1,2,3,4,6} ∅ (2)",
  "h.momentCut {3,4} {0,2} (1)",
  "h.momentCut {0,1,5,6} ∅ (1)",
  "h.momentCut {0,1,4} {0} (1)",
  "h.momentCut {0,1,2,4} ∅ (1)",
  "h.momentCut {1,4,5} {2} (1)",
  "h.momentCut {0,3,4,5} ∅ (1)",
  "h.momentCut {1,2,4,5} ∅ (1)",
  "h.momentCut {1,4,5} {1} (1)",
  "h.momentCut {0,2,6} {1} (1)",
  "h.momentCut {1,4,6} {1} (1)",
  "h.momentCut {0,2,4,6} {0} (1)",
  "h.momentCut {0,2,5} {1} (1)",
  "symCut h.toModel st (![0,2,1,4,3,6,5]) (![0,1,2])",
  "h.momentCut {1,2,3,4} {0} (1)",
  "h.momentCut {0,1,4,5} ∅ (1)",
  "h.momentCut {2,3,6} {2} (1)",
  "h.momentCut {0,2,3,5} ∅ (1)",
  "symCut h.toModel st (![1,0,2,3,4,6,5]) (![0,1,2])",
  "h.momentCut {0,1,2,6} {1} (1)",
  "h.momentCut {1,2} {0,1} (1)",
  "h.momentCut {1,3,4,6} {0} (1)",
  "h.momentCut {1,2,4,6} {0} (1)",
  "symCut h.toModel st (![0,1,3,2,4,6,5]) (![0,2,1])",
  "symCut h.toModel st (![1,0,3,2,4,6,5]) (![0,2,1])",
  "h.momentCut {2,3,4} {2} (1)",
  "h.momentCut {2,3,5} {0} (1)",
  "h.momentCut {2,3,4,6} {2} (1)",
  "h.pairCut 0 3",
  "h.pairCut 0 6",
  "h.momentCut {0,1,3,6} ∅ (1)",
  "h.momentCut {2,3,5} {1} (1)",
  "h.momentCut {0,1,2,3,4,5} ∅ (2)",
  "h.momentCut {0,1,4} ∅ (1)",
  "h.momentCut {1,3,5} {1} (1)",
  "h.momentCut {0,1,2} {1} (1)",
  "h.momentCut {2,3,6} {1} (1)",
  "h.momentCut {1,4,6} {2} (1)",
  "h.momentCut {0,3,4} ∅ (1)",
  "h.momentCut {0,3,4,6} {0} (1)",
  "h.momentCut {0,2,3,6} {0} (1)",
  "h.momentCut {1,2,3,6} {1} (1)",
  "symCut h.toModel st (![0,2,1,4,3,5,6]) (![1,0,2])",
  "h.momentCut {3,5,6} {0,2} (1)",
  "symCut h.toModel st (![0,4,3,2,1,5,6]) (![0,2,1])",
  "h.momentCut {2,3,5,6} {1} (1)",
  "h.colCut 3 1",
  "h.momentCut {1,2,3,4} ∅ (1)",
  "h.momentCut {0,2,5} {0} (1)",
  "h.momentCut {1,2,3,4,5,6} ∅ (2)",
  "h.momentCut {0,2,5,6} ∅ (1)",
  "symCut h.toModel st (![1,0,2,4,3,5,6]) (![0,1,2])",
  "symCut h.toModel st (![2,1,0,5,6,3,4]) (![1,0,2])",
  "h.momentCut {0,5,6} {1} (1)",
  "h.momentCut {0,1,2} {0,1} (1)",
  "h.momentCut {0,1,2,4} {0} (1)",
  "h.momentCut {0,1,5,6} {1} (1)",
  "h.momentCut {0,3,4} {2} (1)",
  "symCut h.toModel st (![0,3,4,5,6,1,2]) (![2,0,1])",
  "h.momentCut {0,2,3,4,5,6} ∅ (2)",
  "h.momentCut {0,2,4} ∅ (1)",
  "h.momentCut {0,4,6} ∅ (1)",
  "h.momentCut {0,1,2,3,4,5,6} ∅ (2)",
  "h.momentCut {0,1,5} {0} (1)"
]

private meta def expand (v : Nat) : Nat := Id.run do
  let mut x := 0
  let mut k := 0
  for i in [:7] do
    for j in [i+1:7] do
      if v.testBit k then x := x ||| (1 <<< (7*i+j))
      k := k+1
  return x

private meta def arguments (v : Nat) :=
  (if v.testBit 0 then " h" else "") ++ (if v.testBit 1 then " st" else "") ++
    (if v.testBit 2 then " hn" else "")

private meta def decodeOrbit : Reader (Array String) := do
  let mut args : Array Nat := #[]
  let mut out := #[]
  for i in [:(← nextNat)] do
    let a := expand (← nextNat)
    let b := expand (← nextNat)
    let tag ← nextNat
    let mut useVars := 0
    let mut proof := ""
    if tag == 0 then
      let mut pieces := []
      for _ in [:(← nextNat)] do
        let step ← nextNat
        let id := step / 64
        let some flags := args[id]? | throw "unknown premise"
        useVars := useVars ||| flags
        pieces := ("(add " ++ toString (step%64) ++ " (c" ++ toString id ++
          arguments flags ++ ") ") :: pieces
      proof := "propagate " ++ pieces.foldl (fun t p => p ++ t ++ ")") "(nil (flags t))"
    else
      let some rule := rules[tag-1]? | throw "unknown orbit rule"
      useVars := if rule.startsWith "symCut " then 3 else if rule == "reject hn" then 4 else 1
      proof := rule
    args := args.push useVars
    out := out.push ("include" ++ arguments useVars ++ " in\nprivate theorem c" ++ toString i ++
      " : Cut (flags t) " ++ toString a ++ " " ++ toString b ++ " := " ++
      proof ++ " (by decide +kernel)")
  return out

elab "orbitProof " s:str : command => do
  let .ok raw := unpack s.getString | throwError "invalid orbit digits"
  let .ok (cmds,[]) := decodeOrbit.run raw | throwError "invalid orbit stream"
  for src in cmds, i in [:cmds.size] do
    let .ok stx := Parser.runParserCategory (← getEnv) `command src
      | throwError "bad orbit declaration {i}"
    elabCommand stx

end LeapsInBounds.Proofs.TriangleAdvice
