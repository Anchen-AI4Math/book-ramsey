module

public import LeapsInBounds.Proofs.SevenLowActualAttachments
public import LeapsInBounds.Proofs.SevenLowAssign

@[expose] public section

/-!
# A numbered graph satisfies every linear cell constraint

The actual high-high red edges supply the 153 pair variables. This module
connects list counts to the matrix sums; it never makes a SAT or certificate
assumption. The remaining constant bounds (including the upper bounds which
Good requires to be no larger than the number of terms) are checked on the
nineteen small cell data tables.
-/

namespace LeapsInBounds.Proofs.SevenLowGood

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.SevenLowMatrixCounts
open LeapsInBounds.Proofs.SevenLowCanonical
open LeapsInBounds.Proofs.SevenLowArchiveCoverage
open LeapsInBounds.Proofs.SevenLowAttachmentMoments
open LeapsInBounds.Proofs.SevenLowActualAttachments
open LeapsInBounds.Proofs.SevenLowResidualCover
open LeapsInBounds.Proofs.SevenLow.CaseCNF
open LeapsInBounds.Proofs.SevenLow.Assign
open scoped BigOperators

def masksData (k : Nat) : List (List Bool) :=
  (List.range 7).map (fun i => (List.range 7).map (fun j => cellAdj k i j))

def groupsData (k : Nat) : List (List Bool) :=
  (SevenLowAttachments.cellGroups.getD k []).map groupBits

theorem groupsData_length : ∀ k : Fin 19, (groupsData k.val).length = 18 := by decide

theorem group_bit_data : ∀ (k : Fin 19) (z : Fin 18) (i : Fin 7),
    ((groupsData k.val).getD z.val []).getD i.val false =
      decide (i ∈ cellLabelAt k.val z) := by
  decide

theorem group_popcount_data : ∀ (k : Fin 19) (z : Fin 18),
    popcount ((groupsData k.val).getD z.val []) = (cellLabelAt k.val z).card := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inner_popcount_data : ∀ (k : Fin 19) (z : Fin 18) (i : Fin 7),
    (popcount (((masksData k.val).getD i.val []).zipWith (fun a b => a && b)
      ((groupsData k.val).getD z.val [])) : ℤ) =
      ∑ j : Fin 7, if cellAdj k.val i.val j.val &&
        decide (j ∈ cellLabelAt k.val z) then (1 : ℤ) else 0 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem data_bounds_checked : ∀ (k : Fin 19) (z : Fin 18),
    (groupCons (masksData k.val) (groupsData k.val) z.val).all
      (fun c => decide (0 ≤ c.2.1 ∧ c.2.1 ≤ (c.1.length : ℤ))) = true := by
  decide

def highPairs : List (Nat × Nat) :=
  (List.range 18).flatMap (fun i =>
    ((List.range 18).filter (fun j => i < j)).map (fun j => (i,j)))

theorem pair_lookup : ∀ i j : Fin 18, i ≠ j →
    highPairs.getD (pairIndex 18 i.val j.val) (0,0) =
      (min i.val j.val, max i.val j.val) := by
  decide

def idx18 (i : Nat) : Fin 18 := ⟨i % 18, Nat.mod_lt _ (by decide)⟩

theorem idx18_val (i : Fin 18) : idx18 i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

variable {A : Fin 25 → Fin 25 → ℤ}

/-- Read the unordered high pair numbered v (DIMACS numbering, starting at 1). -/
def pairAssignment (n : CellNumbering A) (v : Nat) : Bool :=
  let ij := highPairs.getD (v - 1) (0,0)
  decide (A (n.high (idx18 ij.1)).1 (n.high (idx18 ij.2)).1 = 1)

theorem pairAssignment_eval (h : Avoiding 2 9 A) (n : CellNumbering A)
    (z w : Fin 18) (hne : z ≠ w) :
    pairAssignment n (pairId 18 z.val w.val) =
      decide (A (n.high z).1 (n.high w).1 = 1) := by
  unfold pairAssignment
  have he : pairId 18 z.val w.val - 1 = pairIndex 18 z.val w.val := by
    unfold pairId
    omega
  rw [he, pair_lookup z w hne]
  by_cases hle : z.val ≤ w.val
  · simp [min_eq_left hle, max_eq_right hle, idx18_val]
  · have hle' : w.val ≤ z.val := by omega
    simp only [min_eq_right hle', max_eq_left hle', idx18_val]
    rw [h.symm (n.high w).1 (n.high z).1]

/-- The count of true edge literals is the corresponding weighted high sum.
The excluded diagonal contributes zero because the matrix is loopless. -/
theorem count_terms (h : Avoiding 2 9 A) (n : CellNumbering A)
    (z : Fin 18) (q : Nat → Bool) :
    (countTrue (pairAssignment n)
      (((List.range 18).filter (fun w => q w && w != z.val)).map
        (fun w => (pairId 18 z.val w, true))) : ℤ) =
      ∑ w : Fin 18, if q w.val then A (n.high z).1 (n.high w).1 else 0 := by
  unfold countTrue
  rw [← List.countP_eq_length_filter, List.countP_map, List.countP_filter, range_count_int]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Function.comp_apply, litTrue]
  by_cases he : w = z
  · subst w
    simp [h.loopless]
  · have hval : w.val ≠ z.val := fun hh => he (Fin.ext hh)
    simp only [pairAssignment_eval h n z w (Ne.symm he)]
    cases hq : q w.val <;> rcases h.binary (n.high z).1 (n.high w).1 with hb | hb <;>
      simp [hval, hq, hb]

theorem group_bit_graph (n : CellNumbering A) (z : Fin 18) (i : Fin 7) :
    ((groupsData n.k).getD z.val []).getD i.val false =
      decide (A (n.low i).1 (n.high z).1 = 1) := by
  rw [group_bit_data ⟨n.k,n.hk⟩ z i]
  simp only [n.high_label z i]

theorem group_card_graph (h : Avoiding 2 9 A) (n : CellNumbering A) (z : Fin 18) :
    ((cellLabelAt n.k z).card : ℤ) = lowInc A (n.high z).1 := by
  have he : (Finset.univ : Finset (Fin 7)).filter
      (fun i => A (n.high z).1 (n.low i).1 = 1) = cellLabelAt n.k z := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h.symm (n.high z).1 (n.low i).1]
    exact n.high_label z i
  have hc := binary_sum_eq_card (Finset.univ : Finset (Fin 7))
    (fun i => A (n.high z).1 (n.low i).1) (fun i _ => h.binary _ _)
  rw [he] at hc
  exact hc.symm.trans (sum_numbered (lowVertices A) n.low (A (n.high z).1))

theorem inner_count_graph (h : Avoiding 2 9 A) (n : CellNumbering A)
    (z : Fin 18) (i : Fin 7) :
    (popcount (((masksData n.k).getD i.val []).zipWith (fun a b => a && b)
      ((groupsData n.k).getD z.val [])) : ℤ) =
      ∑ v ∈ lowVertices A, A (n.low i).1 v * A (n.high z).1 v := by
  rw [inner_popcount_data ⟨n.k,n.hk⟩ z i]
  calc
    (∑ j : Fin 7, if cellAdj n.k i.val j.val && decide (j ∈ cellLabelAt n.k z)
      then (1 : ℤ) else 0) =
      ∑ j : Fin 7, A (n.low i).1 (n.low j).1 * A (n.high z).1 (n.low j).1 := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [← n.low_adj i j, ← n.high_label z j,
          h.symm (n.high z).1 (n.low j).1]
        rcases h.binary (n.low i).1 (n.low j).1 with hi | hi <;>
          rcases h.binary (n.low j).1 (n.high z).1 with hz | hz <;> simp [hi, hz]
    _ = _ := sum_numbered (lowVertices A) n.low
      (fun v => A (n.low i).1 v * A (n.high z).1 v)

def degreeCons (k z : Nat) : Cons :=
  (((List.range 18).filter (fun w => w != z)).map (fun w => (pairId 18 z w, true)),
    (9 : ℤ) - (popcount ((groupsData k).getD z []) : ℤ), true)

def mixedCons (k z i : Nat) : Cons :=
  (((List.range 18).filter (fun w => w != z)).filter
    (fun w => ((groupsData k).getD w []).getD i false) |>.map (fun w => (pairId 18 z w, true)),
    (3 : ℤ) - (if ((groupsData k).getD z []).getD i false then 1 else 0) -
      (popcount (((masksData k).getD i []).zipWith (fun a b => a && b)
        ((groupsData k).getD z [])) : ℤ), decide (i < 6))

theorem cons_split (k : Fin 19) (z : Nat) :
    groupCons (masksData k.val) (groupsData k.val) z =
      degreeCons k.val z :: (List.range 7).map (mixedCons k.val z) := by
  unfold groupCons degreeCons mixedCons
  rw [groupsData_length k]

theorem degree_count (h : Avoiding 2 9 A) (n : CellNumbering A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9) (z : Fin 18) :
    (countTrue (pairAssignment n) (degreeCons n.k z.val).1 : ℤ) =
      (degreeCons n.k z.val).2.1 := by
  have hc := count_terms h n z (fun _ => true)
  simp only [Bool.true_and, if_true] at hc
  unfold degreeCons
  dsimp only
  rw [hc, sum_numbered (highVertices A) n.high (A (n.high z).1),
    high_internal_degree degrees (n.high z).2,
    group_popcount_data ⟨n.k,n.hk⟩ z, group_card_graph h n z]

theorem mixed_count (h : Avoiding 2 9 A) (n : CellNumbering A)
    (z : Fin 18) (i : Fin 7) :
    (countTrue (pairAssignment n) (mixedCons n.k z.val i.val).1 : ℤ) =
      ∑ v ∈ highVertices A, A (n.low i).1 v * A (n.high z).1 v := by
  unfold mixedCons
  dsimp only
  rw [List.filter_filter, count_terms h n z
    (fun w => ((groupsData n.k).getD w []).getD i.val false)]
  calc
    (∑ w : Fin 18, if ((groupsData n.k).getD w.val []).getD i.val false
      then A (n.high z).1 (n.high w).1 else 0) =
      ∑ w : Fin 18, A (n.low i).1 (n.high w).1 * A (n.high z).1 (n.high w).1 := by
        apply Finset.sum_congr rfl
        intro w _
        rw [group_bit_graph n w i]
        rcases h.binary (n.low i).1 (n.high w).1 with ha | ha <;> simp [ha]
    _ = _ := sum_numbered (highVertices A) n.high
      (fun v => A (n.low i).1 v * A (n.high z).1 v)

theorem mixed_bound (h : Avoiding 2 9 A) (n : CellNumbering A)
    (z : Fin 18) (i : Fin 7) :
    (mixedCons n.k z.val i.val).2.1 =
      3 - A (n.low i).1 (n.high z).1 -
        (∑ v ∈ lowVertices A, A (n.low i).1 v * A (n.high z).1 v) := by
  unfold mixedCons
  dsimp only
  rw [group_bit_graph n z i, bit_as_int h, inner_count_graph h n z i]

/-- The numbered graph satisfies every constraint of its cell. -/
theorem good_of_numbering (h : Avoiding 2 9 A) (h9 : ∀ u, deg A u ≤ 9)
    (edges : redEdgeCount A = 109) (n : CellNumbering A) :
    ∀ z ∈ List.range (groupsData n.k).length,
      ∀ c ∈ groupCons (masksData n.k) (groupsData n.k) z, Good (pairAssignment n) c := by
  have degrees := degrees_eight_or_nine h h9
  have count := low_count_109 h degrees edges
  intro z hz c hc
  have hz18 : z < 18 := by
    have hh := List.mem_range.mp hz
    rw [groupsData_length ⟨n.k,n.hk⟩] at hh
    exact hh
  let Z : Fin 18 := ⟨z,hz18⟩
  have hb : 0 ≤ c.2.1 ∧ c.2.1 ≤ (c.1.length : ℤ) :=
    of_decide_eq_true (List.all_eq_true.mp (data_bounds_checked ⟨n.k,n.hk⟩ Z) c hc)
  rw [cons_split ⟨n.k,n.hk⟩ z] at hc
  change c ∈ degreeCons n.k z :: (List.range 7).map (mixedCons n.k z) at hc
  rcases List.mem_cons.mp hc with hdeg | hmix
  · subst c
    have hcnt := degree_count h n degrees Z
    change (countTrue (pairAssignment n) (degreeCons n.k z).1 : ℤ) =
      (degreeCons n.k z).2.1 at hcnt
    refine ⟨hb.1, hb.2, ?_, ?_⟩
    · intro _
      omega
    · intro hh
      simp [degreeCons] at hh
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmix
    let I : Fin 7 := ⟨i,List.mem_range.mp hi⟩
    have hcnt := mixed_count h n Z I
    have hbound := mixed_bound h n Z I
    have hle := mixed_high_common_le h degrees (n.low I).2 (n.high Z).2
    change (countTrue (pairAssignment n) (mixedCons n.k z i).1 : ℤ) =
      ∑ v ∈ highVertices A, A (n.low I).1 v * A (n.high Z).1 v at hcnt
    change (mixedCons n.k z i).2.1 = _ at hbound
    refine ⟨hb.1, hb.2, ?_, ?_⟩
    · intro ht
      have hi6 : I ≠ 6 := by
        intro he
        have hval : i = 6 := congrArg Fin.val he
        simp [mixedCons, hval] at ht
      have heq := mixed_high_common_eq h degrees count (n.low I).2 (n.high Z).2
        (n.ordinary I hi6)
      omega
    · intro _
      omega

end LeapsInBounds.Proofs.SevenLowGood
