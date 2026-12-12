module
public import LeapsInBounds.Proofs.BookRamseyDefectDuoTransport
public import LeapsInBounds.Proofs.BookRamseyDefectForced

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Duo

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

private abbrev q := Five.designs[36].model

/-- The five mixed capacities sum to the entire high degree. Every neighbour
hits at least one low, so the six double-attachment cells must be empty. -/
private theorem saturate (r : List ℕ) (len : r.length = 11) (a b c d e : ℕ)
    (sum : a+b+c+d+e = 7)
    (deg7 : (∑ j : Fin 11, (r.getD j.val 0 : ℤ)) = 7)
    (h0 : (∑ j : Fin 11, if (rootLabel q j).testBit 0 then (r.getD j.val 0 : ℤ) else 0) ≤ a)
    (h1 : (∑ j : Fin 11, if (rootLabel q j).testBit 1 then (r.getD j.val 0 : ℤ) else 0) ≤ b)
    (h2 : (∑ j : Fin 11, if (rootLabel q j).testBit 2 then (r.getD j.val 0 : ℤ) else 0) ≤ c)
    (h3 : (∑ j : Fin 11, if (rootLabel q j).testBit 3 then (r.getD j.val 0 : ℤ) else 0) ≤ d)
    (h4 : (∑ j : Fin 11, if (rootLabel q j).testBit 4 then (r.getD j.val 0 : ℤ) else 0) ≤ e) :
    r = [a,b,c,0,d,0,0,e,0,0,0] := by
  have labels : (fun j : Fin 11 => rootLabel q j) = fun j => ([1,2,4,6,8,9,12,16,17,18,24] : List ℕ).getD j.val 0 := by
    funext j
    rfl
  simp only [show ∀ j : Fin 11, rootLabel q j = ([1,2,4,6,8,9,12,16,17,18,24] : List ℕ).getD j.val 0 from congrFun labels] at h0 h1 h2 h3 h4
  rw [Fin.sum_univ_def] at deg7 h0 h1 h2 h3 h4
  let t := fun i : ℕ => (r.getD i 0 : ℤ)
  change t 0 + (t 1 + (t 2 + (t 3 + (t 4 + (t 5 + (t 6 + (t 7 + (t 8 + (t 9 + (t 10 + (0))))))))))) = 7 at deg7
  change t 0 + (0 + (0 + (0 + (0 + (t 5 + (0 + (0 + (t 8 + (0 + (0 + (0))))))))))) ≤ a at h0
  change 0 + (t 1 + (0 + (t 3 + (0 + (0 + (0 + (0 + (0 + (t 9 + (0 + (0))))))))))) ≤ b at h1
  change 0 + (0 + (t 2 + (t 3 + (0 + (0 + (t 6 + (0 + (0 + (0 + (0 + (0))))))))))) ≤ c at h2
  change 0 + (0 + (0 + (0 + (t 4 + (t 5 + (t 6 + (0 + (0 + (0 + (t 10 + (0))))))))))) ≤ d at h3
  change 0 + (0 + (0 + (0 + (0 + (0 + (0 + (t 7 + (t 8 + (t 9 + (t 10 + (0))))))))))) ≤ e at h4
  have nn : 0 ≤ t 3 ∧ 0 ≤ t 5 ∧ 0 ≤ t 6 ∧ 0 ≤ t 8 ∧ 0 ≤ t 9 ∧ 0 ≤ t 10 :=
    by unfold t; omega
  have eq : t 0 = a ∧ t 1 = b ∧ t 2 = c ∧ t 3 = 0 ∧ t 4 = d ∧ t 5 = 0 ∧
      t 6 = 0 ∧ t 7 = e ∧ t 8 = 0 ∧ t 9 = 0 ∧ t 10 = 0 := by omega
  clear nn deg7 h0 h1 h2 h3 h4 sum
  apply List.ext_getElem
  · exact len
  intro j hj hk
  have lt : j < 11 := hj.trans_eq len
  have he : (r[j] : ℤ) = t j := by simp [t, List.getD_eq_getElem?_getD, hj]
  apply Int.ofNat_inj.mp
  rw [he]
  rcases eq with ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩
  interval_cases j
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10

theorem trio {A : Fin 25 → Fin 25 → ℤ}
    {a : Fin 5 ≃ {u // u ∈ lowVertices A}}
    {b : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A}}
    (h : RealizedQuot Five.designs[36].model A a b) :
    A (b 8).1 (b 12).1 = 0 ∧
    highCounts (qm := Five.designs[36].model) b (rootCells Five.designs[36].model) (8 : Fin 20) =
      [1,1,1,0,2,0,0,2,0,0,0] ∧
    highCounts (qm := Five.designs[36].model) b (rootCells Five.designs[36].model) (12 : Fin 20) =
      [1,2,1,0,1,0,0,2,0,0,0] := by
  have len (v : Fin 20) : (highCounts (qm := q) b (rootCells q) v).length = 11 := by
    unfold highCounts rowCountVec
    rw [List.length_map]
    rfl
  refine ⟨Five.missing 5 (8,12,15) (by decide) h, ?_, ?_⟩
  · exact saturate _ (len 8) 1 1 1 2 2 rfl (counts_degree h h.partition (8 : Fin 20))
      (rootCounts_mixed_bounds h (8 : Fin 20) (0 : Fin 5)).2 (rootCounts_mixed_bounds h (8 : Fin 20) (1 : Fin 5)).2
      (rootCounts_mixed_bounds h (8 : Fin 20) (2 : Fin 5)).2 (rootCounts_mixed_bounds h (8 : Fin 20) (3 : Fin 5)).2
      (rootCounts_mixed_bounds h (8 : Fin 20) (4 : Fin 5)).2
  · exact saturate _ (len 12) 1 2 1 1 2 rfl (counts_degree h h.partition (12 : Fin 20))
      (rootCounts_mixed_bounds h (12 : Fin 20) (0 : Fin 5)).2 (rootCounts_mixed_bounds h (12 : Fin 20) (1 : Fin 5)).2
      (rootCounts_mixed_bounds h (12 : Fin 20) (2 : Fin 5)).2 (rootCounts_mixed_bounds h (12 : Fin 20) (3 : Fin 5)).2
      (rootCounts_mixed_bounds h (12 : Fin 20) (4 : Fin 5)).2

#print axioms trio
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Duo
