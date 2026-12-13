module

public import LeapsInBounds.Proofs.SevenLowGood
public import LeapsInBounds.Proofs.Book310.NativeTrust.LratAdapter

@[expose] public section

/-! Hints are lists of clause ids packed in base 16384. The low digit
names the conflict. Resolve backwards to propose a clause and reconstruct
its RUP annotations. Decoding has no soundness obligation. Acceptance by
the existing bit checker on the generated formula is the only evidence. -/
namespace LeapsInBounds.Proofs.SevenLow.Cells

open Std.Sat LratBits SevenLowGood CaseCNF

abbrev cellMasks := masksData
abbrev cellGroups := groupsData
def cellCNFList (k : Nat) := caseCNFList (cellMasks k) (cellGroups k)
def cellCNF (k : Nat) : CNF Nat := ⟨((cellCNFList k).map CNF.Clause.ofLiterals).toArray⟩

/-- Index of the unique opposite bit, for the 13-bit variable range.
On a malformed hint the checker can reject the proposed annotation. -/
def indexAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n+1, b, acc =>
    let d := 1 <<< n
    let q := b >>> d
    cond (Nat.beq q 0) (indexAux n b acc) (indexAux n q (acc + d))

def chain (t : CTrie) (id : Nat) : Nat → Nat → Nat → Nat → List (Nat × Nat) → BAct
  | 0, _, _, _, _ => .unsupported
  | fuel+1, code, p, n, hs =>
    cond (Nat.beq code 0) (.rup id p n hs)
      (let h := code % 16384
       match t.get h with
       | none => .unsupported
       | some (a,b) =>
         let v := (a &&& n) ||| (b &&& p)
         chain t id fuel (code / 16384) ((p ||| a) ^^^ v) ((n ||| b) ^^^ v)
           ((h, indexAux 13 v 0) :: hs))

def unpack : List Nat → Nat → CTrie → List BAct
  | [], _, _ => []
  | code :: codes, id, t =>
    match chain t id 256 code 0 0 [] with
    | .unsupported => [.unsupported]
    | .rup i p n hs =>
      .rup i p n hs :: (match CTrie.ins 64 t i (p,n) with
        | .nil => unpack codes (id+1) .nil
        | .node v l r => unpack codes (id+1) (.node v l r))

def actions (k : Nat) (codes : List Nat) : List (List BAct) :=
  [unpack codes 11000 (initTrie (cellCNFList k) 1 .nil)]

theorem refute (k : Nat) (codes : List Nat)
    (h : checkBits (cellCNFList k) (actions k codes) = true) : (cellCNF k).Unsat :=
  unsat_of_checkBits _ (actions k codes) (by
    simpa only [toL, cellCNF, List.toList_toArray, List.map_map, Function.comp_def,
      CNF.Clause.literals_ofLiterals, List.map_id'] using h)

end LeapsInBounds.Proofs.SevenLow.Cells
