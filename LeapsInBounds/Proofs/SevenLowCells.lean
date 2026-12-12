module

public import Mathlib.Tactic
public import LeapsInBounds.Proofs.SevenLow.Case000Bits
public import LeapsInBounds.Proofs.SevenLow.Case000Data
public import LeapsInBounds.Proofs.SevenLow.Case000Formula
public import LeapsInBounds.Proofs.SevenLow.Case001Bits
public import LeapsInBounds.Proofs.SevenLow.Case001Data
public import LeapsInBounds.Proofs.SevenLow.Case001Formula
public import LeapsInBounds.Proofs.SevenLow.Case002Bits
public import LeapsInBounds.Proofs.SevenLow.Case002Data
public import LeapsInBounds.Proofs.SevenLow.Case002Formula
public import LeapsInBounds.Proofs.SevenLow.Case003Bits
public import LeapsInBounds.Proofs.SevenLow.Case003Data
public import LeapsInBounds.Proofs.SevenLow.Case003Formula
public import LeapsInBounds.Proofs.SevenLow.Case004Bits
public import LeapsInBounds.Proofs.SevenLow.Case004Data
public import LeapsInBounds.Proofs.SevenLow.Case004Formula
public import LeapsInBounds.Proofs.SevenLow.Case005Bits
public import LeapsInBounds.Proofs.SevenLow.Case005Data
public import LeapsInBounds.Proofs.SevenLow.Case005Formula
public import LeapsInBounds.Proofs.SevenLow.Case006Bits
public import LeapsInBounds.Proofs.SevenLow.Case006Data
public import LeapsInBounds.Proofs.SevenLow.Case006Formula
public import LeapsInBounds.Proofs.SevenLow.Case007Bits
public import LeapsInBounds.Proofs.SevenLow.Case007Data
public import LeapsInBounds.Proofs.SevenLow.Case007Formula
public import LeapsInBounds.Proofs.SevenLow.Case008Bits
public import LeapsInBounds.Proofs.SevenLow.Case008Data
public import LeapsInBounds.Proofs.SevenLow.Case008Formula
public import LeapsInBounds.Proofs.SevenLow.Case009Bits
public import LeapsInBounds.Proofs.SevenLow.Case009Data
public import LeapsInBounds.Proofs.SevenLow.Case009Formula
public import LeapsInBounds.Proofs.SevenLow.Case010Bits
public import LeapsInBounds.Proofs.SevenLow.Case010Data
public import LeapsInBounds.Proofs.SevenLow.Case010Formula
public import LeapsInBounds.Proofs.SevenLow.Case011Bits
public import LeapsInBounds.Proofs.SevenLow.Case011Data
public import LeapsInBounds.Proofs.SevenLow.Case011Formula
public import LeapsInBounds.Proofs.SevenLow.Case012Bits
public import LeapsInBounds.Proofs.SevenLow.Case012Data
public import LeapsInBounds.Proofs.SevenLow.Case012Formula
public import LeapsInBounds.Proofs.SevenLow.Case013Bits
public import LeapsInBounds.Proofs.SevenLow.Case013Data
public import LeapsInBounds.Proofs.SevenLow.Case013Formula
public import LeapsInBounds.Proofs.SevenLow.Case014Bits
public import LeapsInBounds.Proofs.SevenLow.Case014Data
public import LeapsInBounds.Proofs.SevenLow.Case014Formula
public import LeapsInBounds.Proofs.SevenLow.Case015Bits
public import LeapsInBounds.Proofs.SevenLow.Case015Data
public import LeapsInBounds.Proofs.SevenLow.Case015Formula
public import LeapsInBounds.Proofs.SevenLow.Case016Bits
public import LeapsInBounds.Proofs.SevenLow.Case016Data
public import LeapsInBounds.Proofs.SevenLow.Case016Formula
public import LeapsInBounds.Proofs.SevenLow.Case017Bits
public import LeapsInBounds.Proofs.SevenLow.Case017Data
public import LeapsInBounds.Proofs.SevenLow.Case017Formula
public import LeapsInBounds.Proofs.SevenLow.Case018Bits
public import LeapsInBounds.Proofs.SevenLow.Case018Data
public import LeapsInBounds.Proofs.SevenLow.Case018Formula

@[expose] public section

/-!
# The nineteen cell formulas, and one theorem saying all of them are unsatisfiable

The 109-edge branch is certified cell by cell.  Each cell has its own archived
formula and its own archived LRAT proof, and the modules imported above establish,
for each cell, that the formula `CaseCNF` builds from the cell's masks and groups is
the archived one and that the archived certificate refutes it.

This module is the single place where those nineteen facts are collected:

* `cellMasks`, `cellGroups` — the cell tables, read off the per-case modules;
* `cellCNF k` — the formula of cell `k`, built from those tables;
* `cellCNFList_eq` — that formula is the archived clause list of cell `k`;
* `cellCNF_unsat` — every cell formula is unsatisfiable.

Downstream, a graph that produces a satisfying assignment of `cellCNF k` therefore
contradicts `cellCNF_unsat k`, with no certificate hypothesis in sight.
-/

namespace LeapsInBounds.Proofs.SevenLow.Cells

open Std.Sat
open LeapsInBounds.Proofs.Rup
open LeapsInBounds.Proofs.SevenLow.CaseCNF

/-- The low graph's vertex masks for cell `k`. -/
def cellMasks : Nat → List (List Bool)
  | 0 => Case000Formula.gmask
  | 1 => Case001Formula.gmask
  | 2 => Case002Formula.gmask
  | 3 => Case003Formula.gmask
  | 4 => Case004Formula.gmask
  | 5 => Case005Formula.gmask
  | 6 => Case006Formula.gmask
  | 7 => Case007Formula.gmask
  | 8 => Case008Formula.gmask
  | 9 => Case009Formula.gmask
  | 10 => Case010Formula.gmask
  | 11 => Case011Formula.gmask
  | 12 => Case012Formula.gmask
  | 13 => Case013Formula.gmask
  | 14 => Case014Formula.gmask
  | 15 => Case015Formula.gmask
  | 16 => Case016Formula.gmask
  | 17 => Case017Formula.gmask
  | 18 => Case018Formula.gmask
  | _ => []

/-- The eighteen outside vertices of cell `k`, as groups of low vertices. -/
def cellGroups : Nat → List (List Bool)
  | 0 => Case000Formula.ggroups
  | 1 => Case001Formula.ggroups
  | 2 => Case002Formula.ggroups
  | 3 => Case003Formula.ggroups
  | 4 => Case004Formula.ggroups
  | 5 => Case005Formula.ggroups
  | 6 => Case006Formula.ggroups
  | 7 => Case007Formula.ggroups
  | 8 => Case008Formula.ggroups
  | 9 => Case009Formula.ggroups
  | 10 => Case010Formula.ggroups
  | 11 => Case011Formula.ggroups
  | 12 => Case012Formula.ggroups
  | 13 => Case013Formula.ggroups
  | 14 => Case014Formula.ggroups
  | 15 => Case015Formula.ggroups
  | 16 => Case016Formula.ggroups
  | 17 => Case017Formula.ggroups
  | 18 => Case018Formula.ggroups
  | _ => []

/-- The low graph index of cell `k`. -/
def cellGraph : Nat → Nat
  | 0 => Case000Formula.graphIndex
  | 1 => Case001Formula.graphIndex
  | 2 => Case002Formula.graphIndex
  | 3 => Case003Formula.graphIndex
  | 4 => Case004Formula.graphIndex
  | 5 => Case005Formula.graphIndex
  | 6 => Case006Formula.graphIndex
  | 7 => Case007Formula.graphIndex
  | 8 => Case008Formula.graphIndex
  | 9 => Case009Formula.graphIndex
  | 10 => Case010Formula.graphIndex
  | 11 => Case011Formula.graphIndex
  | 12 => Case012Formula.graphIndex
  | 13 => Case013Formula.graphIndex
  | 14 => Case014Formula.graphIndex
  | 15 => Case015Formula.graphIndex
  | 16 => Case016Formula.graphIndex
  | 17 => Case017Formula.graphIndex
  | 18 => Case018Formula.graphIndex
  | _ => 0

/-- The archived clause list of cell `k`. -/
def cellArchived : Nat → List Clause
  | 0 => Case000Data.cs
  | 1 => Case001Data.cs
  | 2 => Case002Data.cs
  | 3 => Case003Data.cs
  | 4 => Case004Data.cs
  | 5 => Case005Data.cs
  | 6 => Case006Data.cs
  | 7 => Case007Data.cs
  | 8 => Case008Data.cs
  | 9 => Case009Data.cs
  | 10 => Case010Data.cs
  | 11 => Case011Data.cs
  | 12 => Case012Data.cs
  | 13 => Case013Data.cs
  | 14 => Case014Data.cs
  | 15 => Case015Data.cs
  | 16 => Case016Data.cs
  | 17 => Case017Data.cs
  | 18 => Case018Data.cs
  | _ => []

/-- The formula of cell `k`, in clause form. -/
def cellCNFList (k : Nat) : List Clause := caseCNFList (cellMasks k) (cellGroups k)

/-- The formula of cell `k`, as a `CNF`. -/
def cellCNF (k : Nat) : CNF Nat := ⟨(cellCNFList k).toArray⟩

/-- The formula of cell `k` is the archived formula of cell `k`. -/
theorem cellCNFList_eq (k : Nat) (hk : k < 19) :
    cellCNFList k = cellArchived k := by
  interval_cases k
  · show caseCNFList Case000Formula.gmask Case000Formula.ggroups = Case000Data.cs
    exact Case000Formula.clause_match
  · show caseCNFList Case001Formula.gmask Case001Formula.ggroups = Case001Data.cs
    exact Case001Formula.clause_match
  · show caseCNFList Case002Formula.gmask Case002Formula.ggroups = Case002Data.cs
    exact Case002Formula.clause_match
  · show caseCNFList Case003Formula.gmask Case003Formula.ggroups = Case003Data.cs
    exact Case003Formula.clause_match
  · show caseCNFList Case004Formula.gmask Case004Formula.ggroups = Case004Data.cs
    exact Case004Formula.clause_match
  · show caseCNFList Case005Formula.gmask Case005Formula.ggroups = Case005Data.cs
    exact Case005Formula.clause_match
  · show caseCNFList Case006Formula.gmask Case006Formula.ggroups = Case006Data.cs
    exact Case006Formula.clause_match
  · show caseCNFList Case007Formula.gmask Case007Formula.ggroups = Case007Data.cs
    exact Case007Formula.clause_match
  · show caseCNFList Case008Formula.gmask Case008Formula.ggroups = Case008Data.cs
    exact Case008Formula.clause_match
  · show caseCNFList Case009Formula.gmask Case009Formula.ggroups = Case009Data.cs
    exact Case009Formula.clause_match
  · show caseCNFList Case010Formula.gmask Case010Formula.ggroups = Case010Data.cs
    exact Case010Formula.clause_match
  · show caseCNFList Case011Formula.gmask Case011Formula.ggroups = Case011Data.cs
    exact Case011Formula.clause_match
  · show caseCNFList Case012Formula.gmask Case012Formula.ggroups = Case012Data.cs
    exact Case012Formula.clause_match
  · show caseCNFList Case013Formula.gmask Case013Formula.ggroups = Case013Data.cs
    exact Case013Formula.clause_match
  · show caseCNFList Case014Formula.gmask Case014Formula.ggroups = Case014Data.cs
    exact Case014Formula.clause_match
  · show caseCNFList Case015Formula.gmask Case015Formula.ggroups = Case015Data.cs
    exact Case015Formula.clause_match
  · show caseCNFList Case016Formula.gmask Case016Formula.ggroups = Case016Data.cs
    exact Case016Formula.clause_match
  · show caseCNFList Case017Formula.gmask Case017Formula.ggroups = Case017Data.cs
    exact Case017Formula.clause_match
  · show caseCNFList Case018Formula.gmask Case018Formula.ggroups = Case018Data.cs
    exact Case018Formula.clause_match

/-- **Every one of the nineteen cell formulas is unsatisfiable.** -/
theorem cellCNF_unsat (k : Nat) (hk : k < 19) : (cellCNF k).Unsat := by
  have hlist : cellCNFList k = cellArchived k := cellCNFList_eq k hk
  have hunsat : CNF.Unsat (⟨(cellArchived k).toArray⟩ : CNF Nat) := by
    interval_cases k
    · exact Case000Bits.unsat
    · exact Case001Bits.unsat
    · exact Case002Bits.unsat
    · exact Case003Bits.unsat
    · exact Case004Bits.unsat
    · exact Case005Bits.unsat
    · exact Case006Bits.unsat
    · exact Case007Bits.unsat
    · exact Case008Bits.unsat
    · exact Case009Bits.unsat
    · exact Case010Bits.unsat
    · exact Case011Bits.unsat
    · exact Case012Bits.unsat
    · exact Case013Bits.unsat
    · exact Case014Bits.unsat
    · exact Case015Bits.unsat
    · exact Case016Bits.unsat
    · exact Case017Bits.unsat
    · exact Case018Bits.unsat
  show CNF.Unsat (⟨(cellCNFList k).toArray⟩ : CNF Nat)
  rw [hlist]
  exact hunsat

end LeapsInBounds.Proofs.SevenLow.Cells
