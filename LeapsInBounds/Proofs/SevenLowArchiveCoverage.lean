module

public import LeapsInBounds.Proofs.SevenLowAttachments
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Exact attachment multiplicity and the two canonical graph conventions

The original classifier's canonEdges and the archive's lowGraphs are NOT in
the same order or labelling. The archive map below checks the actual adjacency
matrices, not just the counts. Also, sameGroups in the existing witness checker
only establishes support equality and length; neither implies equality of
multiplicities. Here the stronger conclusion is a genuine List.Perm of the
canonical Boolean labels, sufficient for equal-fibre transport.
-/

namespace LeapsInBounds.Proofs.SevenLowArchiveCoverage

open LeapsInBounds.Proofs.SevenLowCodes
open LeapsInBounds.Proofs.SevenLowAttachments

def groupBits (g : Group) : List Bool :=
  (List.range 7).map (fun i => g.contains i)

def archiveAdj (g i j : Nat) : Bool :=
  (lowMasks.getD g []).getD i [] |>.contains j

def cellAdj (k i j : Nat) : Bool :=
  i != j && (cellEdges.getD k []).contains (min i j, max i j)

/-- The archive indices corresponding to classifier indices 0, 1, 2. -/
def archiveIndex : Fin 3 → Nat
  | 0 => 0
  | 1 => 2
  | _ => 1

/-- Read a classifier graph in the archive's numbering (a pullback). -/
def archivePull : Fin 3 → List Nat
  | 0 => [3,1,2,0,5,4,6]
  | 1 => [0,3,1,2,5,4,6]
  | _ => [0,1,2,3,5,4,6]

theorem archive_index_lt : ∀ k : Fin 3, archiveIndex k < 3 := by decide

theorem archive_pull_mem : ∀ k : Fin 3, archivePull k ∈ perms48 := by decide

theorem archive_adjacency_match :
    ∀ (k : Fin 3) (i j : Fin 7),
      canonAdj k.val (entry (archivePull k) i.val) (entry (archivePull k) j.val) =
        archiveAdj (archiveIndex k) i.val j.val := by
  decide

theorem perm_entries_check :
    perms48.all (fun p => (List.range 7).all (fun i => decide (entry p i < 7))) = true := by
  decide

theorem perm_entry_lt {p : List Nat} (hp : p ∈ perms48) (i : Fin 7) :
    entry p i.val < 7 :=
  of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp perm_entries_check p hp) i.val (List.mem_range.mpr i.isLt))

/-- Turn a certified list of indices into an actual equivalence. -/
noncomputable def permEquiv (p : List Nat) (hp : p ∈ perms48) : Fin 7 ≃ Fin 7 :=
  Equiv.ofBijective (fun i => ⟨entry p i.val, perm_entry_lt hp i⟩)
    ⟨by
        intro i j hij
        apply Fin.ext
        exact perms48_unique hp i.val i.isLt j.val j.isLt (congrArg Fin.val hij),
      by
        intro j
        obtain ⟨i, hi, hij⟩ := perms48_exists hp j.val j.isLt
        exact ⟨⟨i, hi⟩, Fin.ext hij⟩⟩

theorem permEquiv_val (p : List Nat) (hp : p ∈ perms48) (i : Fin 7) :
    (permEquiv p hp i).val = entry p i.val := rfl

theorem permEquiv_root (p : List Nat) (hp : p ∈ perms48) :
    permEquiv p hp 6 = 6 := by
  apply Fin.ext
  exact beq_iff_eq.mp (List.all_eq_true.mp perms48_last p hp)

/-- Unlike sameGroups, this preserves the multiplicity of every attachment. -/
def witnessMultiplicityOk (w : Wit) : Bool :=
  decide (List.Perm
    ((applyGroups w.perm (witGroups w)).map groupBits)
    ((SevenLowAttachments.cellGroups.getD w.cell []).map groupBits))

theorem witness_multiplicities_checked : witnesses.all witnessMultiplicityOk = true := by
  decide

theorem witness_group_perm {w : Wit} (hw : w ∈ witnesses) :
    List.Perm ((applyGroups w.perm (witGroups w)).map groupBits)
      ((SevenLowAttachments.cellGroups.getD w.cell []).map groupBits) :=
  of_decide_eq_true (List.all_eq_true.mp witness_multiplicities_checked w hw)

theorem witness_group_count {w : Wit} (hw : w ∈ witnesses) (b : List Bool) :
    (((applyGroups w.perm (witGroups w)).map groupBits).count b) =
      (((SevenLowAttachments.cellGroups.getD w.cell []).map groupBits).count b) :=
  (witness_group_perm hw).count_eq b

/-- Check the push-forward orientation directly on all ordered low pairs. -/
def witnessAdjOk (w : Wit) : Bool :=
  (List.range 7).all (fun i => (List.range 7).all (fun j =>
    archiveAdj w.graph i j ==
      cellAdj w.cell (entry w.perm i) (entry w.perm j)))

theorem witness_adjacencies_checked : witnesses.all witnessAdjOk = true := by
  decide

theorem witness_adjacency {w : Wit} (hw : w ∈ witnesses) (i j : Fin 7) :
    archiveAdj w.graph i.val j.val =
      cellAdj w.cell (entry w.perm i.val) (entry w.perm j.val) :=
  beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp witness_adjacencies_checked w hw)
      i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt))

theorem witness_bounds_checked :
    witnesses.all (fun w => decide (w.cell < 19) && perms48.contains w.perm) = true := by
  decide

theorem witness_bounds {w : Wit} (hw : w ∈ witnesses) :
    w.cell < 19 ∧ w.perm ∈ perms48 := by
  have h := List.all_eq_true.mp witness_bounds_checked w hw
  simpa only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] using h

end LeapsInBounds.Proofs.SevenLowArchiveCoverage
