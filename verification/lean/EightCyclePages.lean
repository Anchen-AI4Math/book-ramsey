module
public import LeapsInBounds.Proofs.BookRamseyCover

@[expose] public section
namespace LeapsInBounds.Proofs.EightCyclePages

open BookRamseyPageCaps BookRamseyCover

noncomputable def redNeighbors {n : Nat} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun w => G.Adj v w)

/-- Inclusion-exclusion on the third vertices of a blue spine, without truncated subtraction. -/
theorem blue_spine_balance {n : Nat} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (edge : Gᶜ.Adj u v) :
    (commonPages Gᶜ u v).card + (redNeighbors G u).card + (redNeighbors G v).card + 2 =
      n + (commonPages G u v).card := by
  classical
  obtain ⟨different, blue⟩ := (G.compl_adj u v).mp edge
  have reverse : ¬ G.Adj v u := fun e => blue e.symm
  let U := redNeighbors G u
  let V := redNeighbors G v
  let blocked := insert u (insert v (U ∪ V))
  have excludeV : v ∉ U ∪ V := by simp [U, V, redNeighbors, blue]
  have excludeU : u ∉ insert v (U ∪ V) := by simp [U, V, redNeighbors, different, reverse]
  have size : blocked.card = (U ∪ V).card + 2 := by
    rw [show blocked = insert u (insert v (U ∪ V)) from rfl,
      Finset.card_insert_of_notMem excludeU, Finset.card_insert_of_notMem excludeV]
  have redPages : commonPages G u v = U ∩ V := by
    ext w
    simp [commonPages, U, V, redNeighbors]
  have bluePages : commonPages Gᶜ u v = Finset.univ \ blocked := by
    ext w
    simp only [commonPages, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.compl_adj,
      Finset.mem_sdiff, blocked, Finset.mem_insert, Finset.mem_union, U, V, redNeighbors]
    grind
  have cover := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ blocked)
  rw [← bluePages, size, Finset.card_univ, Fintype.card_fin] at cover
  have inclusion := Finset.card_union_add_card_inter U V
  rw [redPages]
  change (commonPages Gᶜ u v).card + U.card + V.card + 2 = n + (U ∩ V).card
  omega

theorem blue_degree_nine {G : SimpleGraph (Fin 25)} {u v : Fin 25} (edge : Gᶜ.Adj u v)
    (du : (redNeighbors G u).card = 9) (dv : (redNeighbors G v).card = 9) :
    (commonPages Gᶜ u v).card = (commonPages G u v).card + 5 := by
  have balance := blue_spine_balance G edge
  omega

noncomputable def redLimit {n : Nat} (G : SimpleGraph (Fin n)) (u v : Fin n) : Nat := by
  classical
  exact if G.Adj u v then 2 else 4

theorem common_red_cap {G : SimpleGraph (Fin 25)} (caps : PageCaps 3 10 G)
    {u v : Fin 25} (different : u ≠ v)
    (du : (redNeighbors G u).card = 9) (dv : (redNeighbors G v).card = 9) :
    (commonPages G u v).card ≤ redLimit G u v := by
  classical
  by_cases edge : G.Adj u v
  · have red := caps.1 u v edge
    simp only [redLimit, if_pos edge]
    omega
  · have be := (G.compl_adj u v).mpr ⟨different, edge⟩
    have blue := caps.2 u v be
    have shift := blue_degree_nine be du dv
    simp only [redLimit, if_neg edge]
    omega

/-- In the archived labelling, separate cycle pages 1..8 from exterior pages 9..24. -/
theorem ring_exterior_partition (G : SimpleGraph (Fin 25)) (u v : Fin 25)
    (root : ¬(G.Adj u 0 ∧ G.Adj v 0)) :
    ((commonPages G u v).filter (fun w => 0 < w.val ∧ w.val < 9)).card +
      ((commonPages G u v).filter (fun w => 9 ≤ w.val)).card = (commonPages G u v).card := by
  classical
  let P := commonPages G u v
  let S := P.filter (fun w => 0 < w.val ∧ w.val < 9)
  let T := P.filter (fun w => 9 ≤ w.val)
  have noZero : (0 : Fin 25) ∉ P := by simpa [P, commonPages] using root
  have partition : S ∪ T = P := by
    ext w
    simp only [S,T,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨hw,_⟩ | ⟨hw,_⟩) <;> exact hw
    · intro hw
      have nonzero : w.val ≠ 0 := by
        intro zero
        have eq : w = 0 := Fin.ext zero
        exact noZero (eq ▸ hw)
      by_cases small : w.val < 9
      · exact Or.inl ⟨hw, by omega, small⟩
      · exact Or.inr ⟨hw, by omega⟩
  have disj : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro w hs ht
    exact (Nat.not_lt_of_ge (Finset.mem_filter.mp ht).2) (Finset.mem_filter.mp hs).2.2
  exact (Finset.card_union_of_disjoint disj).symm.trans (congrArg Finset.card partition)

theorem ring_exterior_cap {G : SimpleGraph (Fin 25)} (caps : PageCaps 3 10 G)
    {u v : Fin 25} (different : u ≠ v)
    (du : (redNeighbors G u).card = 9) (dv : (redNeighbors G v).card = 9)
    (root : ¬(G.Adj u 0 ∧ G.Adj v 0)) :
    ((commonPages G u v).filter (fun w => 0 < w.val ∧ w.val < 9)).card +
      ((commonPages G u v).filter (fun w => 9 ≤ w.val)).card ≤ redLimit G u v := by
  rw [ring_exterior_partition G u v root]
  exact common_red_cap caps different du dv

end LeapsInBounds.Proofs.EightCyclePages
