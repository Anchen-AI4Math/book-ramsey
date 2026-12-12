module

public import LeapsInBounds.Proofs.SevenLowGood
public import LeapsInBounds.Proofs.SevenLowBridge

@[expose] public section

/-!
# The complete 109-edge branch

The graph-side proof is assembled with the nineteen already verified CNFs
and LRAT certificates. The equality checks below are essential: the data
used by the counting argument must be the exact data used by cellCNF.
-/

namespace LeapsInBounds.Proofs.SevenLowFinish

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyUpper25
open LeapsInBounds.Proofs.SevenLow.Cells
open LeapsInBounds.Proofs.SevenLowBridge
open LeapsInBounds.Proofs.SevenLowActualAttachments
open LeapsInBounds.Proofs.SevenLowGood

/-- The graph's low adjacency table is the table used by the certified CNF. -/
theorem cellMasks_eq_data (k : Nat) (hk : k < 19) :
    cellMasks k = masksData k := by
  interval_cases k <;> decide

/-- The high attachment table is also the certified CNF's table, with order
and every repeated attachment retained. -/
theorem cellGroups_eq_data (k : Nat) (hk : k < 19) :
    cellGroups k = groupsData k := by
  interval_cases k <;> decide

/-- The formerly outstanding graph-side obligation. -/
theorem cellCounts : CellCounts where
  produce := by
    intro A h h9 edges
    obtain ⟨n⟩ := exists_cellNumbering h h9 edges
    refine ⟨n.k, pairAssignment n, n.hk, ?_⟩
    rw [cellGroups_eq_data n.k n.hk, cellMasks_eq_data n.k n.hk]
    exact good_of_numbering h h9 edges n

/-- No 109-edge graph in the maximum-degree-nine branch can exist. -/
theorem exclude_109 :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A →
      (∀ u, deg A u ≤ 9) → redEdgeCount A = 109 → False :=
  exclude_109_of_cellCounts cellCounts

/-- The maximum-nine assembly needs only the other three families. -/
structure RemainingMaxNine : Prop where
  exclude_110 : ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A →
    (∀ u, deg A u ≤ 9) → redEdgeCount A = 110 → False
  exclude_111 : ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A →
    (∀ u, deg A u ≤ 9) → redEdgeCount A = 111 → False
  exclude_112 : ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A →
    (∀ u, deg A u ≤ 9) → redEdgeCount A = 112 → False

theorem maxNineFamilies_of_remaining (h : RemainingMaxNine) : MaxNineFamilyCertificates where
  exclude_109 := exclude_109
  exclude_110 := h.exclude_110
  exclude_111 := h.exclude_111
  exclude_112 := h.exclude_112

end LeapsInBounds.Proofs.SevenLowFinish
