module

public import LeapsInBounds.Proofs.SevenLow.Case010Data
public import LeapsInBounds.Proofs.SevenLow.CaseCNF
public import LeapsInBounds.Proofs.SevenLowAttachments

@[expose] public section

/-!
# The archived formula of `case-010` is the formula the cell data determines

This cell is low graph `0` with 18 outside vertices, and the
archived `linear/general.cnf` declares 5436 variables and 10578 clauses.
Three kernel checks tie it to the data this development already carries:

* `masks_agree`, `groups_agree` — the bit vectors below are `lowMasks` and
  `cellGroups` for this cell, read as `List Bool`;
* `clause_match` — `CaseCNF.caseCNFList` on those bits equals `cs`, the archived
  clause list, position by position;
* `nvars_match` — the builder's variable count is 5436, as the DIMACS header says.

So `unsat` from the case module is a statement about *this cell's* formula, not about
an opaque clause list.
-/

namespace LeapsInBounds.Proofs.SevenLow.Case010Formula

open Std.Sat
open LeapsInBounds.Proofs.Rup
open LeapsInBounds.Proofs.SevenLow.CaseCNF
open LeapsInBounds.Proofs.SevenLow.Case010Data
open LeapsInBounds.Proofs.SevenLowAttachments

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- The low graph's vertex masks, bit `i` at position `i`. -/
def gmask : List (List Bool) :=
  [[false,true,true,false,false,false,true], [true,false,false,false,true,false,true], [true,false,false,false,false,true,true], [false,false,false,false,true,true,true], [false,true,false,true,false,true,false], [false,false,true,true,true,false,false], [true,true,true,true,false,false,false]]

/-- The eighteen outside vertices as groups of low vertices. -/
def ggroups : List (List Bool) :=
  [[true,false,false,false,false,false,false], [true,true,false,false,false,false,false], [false,false,true,false,false,false,false], [true,false,true,false,false,false,false], [false,false,false,true,false,false,false], [false,false,false,false,true,false,false], [false,true,false,false,true,false,false], [false,true,false,false,true,false,false], [true,false,false,true,true,false,false], [true,false,false,false,false,true,false], [false,true,false,false,false,true,false], [false,false,true,false,false,true,false], [false,false,false,true,false,true,false], [false,false,true,false,true,true,false], [false,true,false,false,false,false,true], [false,false,true,false,false,false,true], [false,false,false,true,false,false,true], [false,false,false,true,false,false,true]]

/-- The groups again, as vertex lists, to be compared with `cellGroups`. -/
def gvertices : List Group :=
  [[0], [0,1], [2], [0,2], [3], [4], [1,4], [1,4], [0,3,4], [0,5], [1,5], [2,5], [3,5], [2,4,5], [1,6], [2,6], [3,6], [3,6]]

/-- The cell index this case normalises: `10`. -/
def cellIndex : Nat := 10

/-- The low graph index this cell sits over: `0`. -/
def graphIndex : Nat := 0

/-- The bits are the low graph's masks, read off `lowMasks`. -/
theorem masks_agree : gmask = (lowMasks.getD graphIndex []).map maskOf := by decide

/-- The bits are the cell's groups. -/
theorem groups_agree : gvertices = cellGroups.getD cellIndex [] := by decide

/-- **The formula the kernel refuted is the archived formula.** -/
theorem clause_match : caseCNFList gmask ggroups = cs := by decide

/-- The builder's variable count matches the DIMACS header, 5436. -/
theorem nvars_match : caseNVars gmask ggroups = 5436 := by decide

end LeapsInBounds.Proofs.SevenLow.Case010Formula
