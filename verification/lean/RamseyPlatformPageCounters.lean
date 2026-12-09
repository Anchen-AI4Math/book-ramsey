module

public import RamseyCanonicalGraphAtoms
public import LeapsInBounds.Proofs.BookRamseyCover

@[expose] public section

namespace RamseyCNF.PlatformPages

open LeapsInBounds.Proofs.BookRamseyCover LeapsInBounds.Proofs.BookRamseyPageCaps

variable {n : Nat}

noncomputable def redBit (G : SimpleGraph (Fin n)) (u v : Fin n) : Bool := by
  classical
  exact decide (G.Adj u v)

@[simp] theorem redBit_true (G : SimpleGraph (Fin n)) (u v : Fin n) :
    redBit G u v = true ↔ G.Adj u v := by
  classical
  simp [redBit]

@[simp] theorem redBit_false (G : SimpleGraph (Fin n)) (u v : Fin n) :
    redBit G u v = false ↔ ¬ G.Adj u v := by
  classical
  simp [redBit]

theorem redBit_symm (G : SimpleGraph (Fin n)) (u v : Fin n) : redBit G u v = redBit G v u := by
  classical
  by_cases edge : G.Adj u v
  · have reverse : G.Adj v u := edge.symm
    simp [redBit, edge, reverse]
  · have reverse : ¬ G.Adj v u := fun e => edge e.symm
    simp [redBit, edge, reverse]

def coloredGraph (G : SimpleGraph (Fin n)) (color : Bool) : SimpleGraph (Fin n) :=
  if color then G else Gᶜ

theorem colorAdj_iff (G : SimpleGraph (Fin n)) (color : Bool) {u v : Fin n} (different : u ≠ v) :
    (coloredGraph G color).Adj u v ↔ redBit G u v = color := by
  cases color <;> simp [coloredGraph, SimpleGraph.compl_adj, different]

private theorem page_bit_iff (G : SimpleGraph (Fin n)) (color : Bool)
    (u v w : Fin n) (wu : w ≠ u) (wv : w ≠ v) (spine : redBit G u v = color) :
    graphAssignment (List.finRange n) (redBit G) (.triangle color u v w) = true ↔
      (coloredGraph G color).Adj u w ∧ (coloredGraph G color).Adj v w := by
  simp only [graphAssignment, Bool.and_eq_true, beq_iff_eq, spine, true_and,
    colorAdj_iff G color wu.symm, colorAdj_iff G color wv.symm]

private noncomputable def pageList (G : SimpleGraph (Fin n)) (color : Bool) (u v : Fin n) :
    List (Fin n) :=
  (thirdVertices (List.finRange n) u v).filter (fun w =>
    graphAssignment (List.finRange n) (redBit G) (.triangle color u v w))

theorem pageCount_eq_common (G : SimpleGraph (Fin n)) (color : Bool) (u v : Fin n)
    (spine : redBit G u v = color) :
    trueCount (graphAssignment (List.finRange n) (redBit G))
      ((graphPageInputs (List.finRange n) color u v).map (·,true)) =
      (commonPages (coloredGraph G color) u v).card := by
  classical
  have same : (pageList G color u v).toFinset = commonPages (coloredGraph G color) u v := by
    ext w
    simp only [pageList, List.mem_toFinset, thirdVertices, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, commonPages, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨wu,wv⟩, hw⟩
      exact (page_bit_iff G color u v w wu wv spine).1 hw
    · rintro ⟨hu,hv⟩
      refine ⟨⟨hu.ne.symm,hv.ne.symm⟩, ?_⟩
      exact (page_bit_iff G color u v w hu.ne.symm hv.ne.symm spine).2 ⟨hu,hv⟩
  have nodup : (pageList G color u v).Nodup := by
    unfold pageList thirdVertices
    exact ((List.nodup_finRange n).filter _).filter _
  rw [← same, List.toFinset_card_of_nodup nodup]
  have beqTrue (x : Bool) : (x == true) = x := by cases x <;> rfl
  simp only [trueCount, graphPageInputs, List.countP_map, Function.comp_def, literalTrue, beqTrue]
  rw [List.countP_eq_length_filter] <;> rfl

theorem pageCount_zero_of_color_mismatch (G : SimpleGraph (Fin n)) (color : Bool)
    (u v : Fin n) (spine : redBit G u v ≠ color) :
    trueCount (graphAssignment (List.finRange n) (redBit G))
      ((graphPageInputs (List.finRange n) color u v).map (·,true)) = 0 := by
  simp [trueCount, graphPageInputs, List.countP_map, Function.comp_def, literalTrue,
    graphAssignment, spine]

theorem red_page_condition (G : SimpleGraph (Fin n)) (caps : PageCaps 3 10 G) (u v : Fin n) :
    (ModelBlock.upper ((canonicalPageInputs (List.finRange n) true u v).map (·,true)) 2).condition
      (graphAssignment (List.finRange n) (redBit G)) := by
  apply canonicalPageUpper_condition _ _ (redBit_symm G)
  by_cases edge : redBit G u v = true
  · rw [pageCount_eq_common G true u v edge]
    exact Nat.le_of_lt_succ (caps.1 u v ((redBit_true G u v).1 edge))
  · simp [pageCount_zero_of_color_mismatch G true u v edge]

theorem blue_page_condition (G : SimpleGraph (Fin n)) (caps : PageCaps 3 10 G)
    {u v : Fin n} (different : u ≠ v) :
    (ModelBlock.upper ((canonicalPageInputs (List.finRange n) false u v).map (·,true)) 9).condition
      (graphAssignment (List.finRange n) (redBit G)) := by
  apply canonicalPageUpper_condition _ _ (redBit_symm G)
  by_cases edge : redBit G u v = false
  · rw [pageCount_eq_common G false u v edge]
    exact Nat.le_of_lt_succ (caps.2 u v ((colorAdj_iff G false different).2 edge))
  · simp [pageCount_zero_of_color_mismatch G false u v edge]

end RamseyCNF.PlatformPages
