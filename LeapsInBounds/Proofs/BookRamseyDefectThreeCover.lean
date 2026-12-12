module

public import LeapsInBounds.Proofs.BookRamseyDefectThree
public import LeapsInBounds.Proofs.BookRamseyDefectColumn

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {A : Fin 25 → Fin 25 → ℤ}

private theorem collect_counts (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (a : Fin 3 ≃ {u // u ∈ lowVertices A})
    (hs : Monotone (fun i => lowRank A (a i).1)) :
    ∃ c ∈ threeCases, (c.family : ℤ) = A (a 1).1 (a 2).1 ∧
      c.counts = hist8 (spectrum a) := by
  obtain ⟨h01,h02,hxy,hyz,hr⟩ := ordered_low h d a hs
  have h0 := spectrum_total a
  have h1 := spectrum_degree h a 0
  have h2 := spectrum_degree h a 1
  have h3 := spectrum_degree h a 2
  have h4 := spectrum_pair h a 0 1 (by decide)
  have h5 := spectrum_pair h a 0 2 (by decide)
  have h6 := spectrum_pair h a 1 2 (by decide)
  simp only [Fin.sum_univ_three, h.loopless, h.symm (a 1).1 (a 0).1,
    h.symm (a 2).1 (a 0).1, h.symm (a 2).1 (a 1).1, h01, h02,
    zero_mul, mul_zero, mul_one, one_mul, zero_add, add_zero] at h1 h2 h3 h4 h5 h6
  simp only [spectrumSum, show (2 : ℕ)^3 = 8 by decide,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Bool.and_eq_true] at h0 h1 h2 h3 h4 h5 h6
  let n := spectrum a
  let e := A (a 1).1 (a 2).1
  apply classify_counts e _ _ _ n (h.binary _ _) (deficit_nonnegative h _ _)
    (deficit_nonnegative h _ _) (deficit_nonnegative h _ _) hxy hyz hr (by unfold n spectrum; omega)
  · exact h0
  · change 0 + n 1 + 0 + n 3 + 0 + n 5 + 0 + n 7 = 8 - (1 + 1 : ℤ) at h1
    omega
  · change 0 + n 2 + n 3 + 0 + 0 + n 6 + n 7 = 8 - (1 + e) at h2
    omega
  · change 0 + 0 + 0 + n 4 + n 5 + n 6 + n 7 = 8 - (1 + e) at h3
    omega
  · change _ = 2 - e - (0 + 0 + n 3 + 0 + 0 + 0 + n 7) at h4
    simpa using h4
  · change _ = 2 - e - (0 + 0 + 0 + 0 + n 5 + 0 + n 7) at h5
    simpa using h5
  · change _ = 2 - 1 - (0 + 0 + 0 + 0 + 0 + n 6 + n 7) at h6
    simpa using h6
  · unfold n spectrum; omega

theorem cover_111 (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 111) :
    ∃ c ∈ threeCases, ∃ (a : Fin c.model.m ≃ {u // u ∈ lowVertices A})
      (b : Fin c.model.n ≃ {u // u ∈ Finset.univ \ lowVertices A}),
      RealizedQuot c.model A a b := by
  let a₀ := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥(lowVertices A) = 3 by simp [low_count_111 h d edges])).symm
  let f := fun i : Fin 3 => lowRank A (a₀ i).1
  let a := (Tuple.sort f).trans a₀
  have hs : Monotone (fun i => lowRank A (a i).1) := Tuple.monotone_sort f
  obtain ⟨c,hc,he,hf⟩ := collect_counts h d a hs
  have hw := of_decide_eq_true (List.all_eq_true.mp threeCases_checked c hc)
  obtain ⟨hk,hm,hspec,hb,hcount,_⟩ := hw
  refine ⟨c,hc,a,realize_of_spectrum h d c.model (Or.inl rfl) hk hm a ?_ hb ?_⟩
  · have h01 := (ordered_low h d a hs).1
    have h02 := (ordered_low h d a hs).2.1
    intro i j
    change A (a i).1 (a j).1 = if (c.K.getD i.val 0).testBit j.val then 1 else 0
    rw [← hspec i j, he]
    revert i j
    change ∀ i j : Fin 3, A (a i).1 (a j).1 = lowThree (A (a 1).1 (a 2).1) i j
    intro i j
    fin_cases i <;> fin_cases j <;> simp [lowThree, h.loopless, h01, h02,
      h.symm (a 1).1 (a 0).1, h.symm (a 2).1 (a 0).1, h.symm (a 2).1 (a 1).1]
  · intro t ht
    exact (hcount ⟨t,ht⟩).trans ((congrArg (fun l : List ℤ => l.getD t 0) hf).trans
      (value_hist8 (spectrum a) ⟨t,ht⟩))

set_option maxRecDepth 4096 in
theorem threeLabels_sorted : threeCases.all (fun c =>
    decide ((rootLabels c.model).Pairwise (· < ·))) = true := by
  decide +kernel

/-- Remove precisely the double-attachment triangle by the signed column cut. -/
def sixCases : List ThreeCase :=
  [threeCases[0],threeCases[1],threeCases[2],threeCases[4],threeCases[5],threeCases[6]]

theorem cover_111_six (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 111) :
    ∃ c ∈ sixCases, ∃ (a : Fin c.model.m ≃ {u // u ∈ lowVertices A})
      (b : Fin c.model.n ≃ {u // u ∈ Finset.univ \ lowVertices A}),
      RealizedQuot c.model A a b ∧ (rootLabels c.model).Pairwise (· < ·) := by
  obtain ⟨c,hc,a,b,hr⟩ := cover_111 h d edges
  have hs := of_decide_eq_true (List.all_eq_true.mp threeLabels_sorted c hc)
  refine ⟨c,?_,a,b,hr,hs⟩
  have hne : c ≠ threeCases[3] := by
    intro he
    subst c
    exact exclude_columnCases columnCases[0] (List.getElem_mem (by decide)) 1 a b hr
  change c ∈ [threeCases[0],threeCases[1],threeCases[2],threeCases[3],
    threeCases[4],threeCases[5],threeCases[6]] at hc
  simp only [sixCases, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  tauto

end LeapsInBounds.Proofs.BookRamseyDefectQuotient

