import RamseyLexIntervalCNF

namespace RamseyCNF

abbrev EdgePair := Nat × Nat

def InEdgeOrder (pairs : List EdgePair) : Prop :=
  pairs.Pairwise (fun p q => p.1 < q.1)

def BadAt (a : Nat → Bool) (pairs : List EdgePair) (p : EdgePair) : Prop :=
  p ∈ pairs ∧ a p.1 = false ∧ a p.2 = true ∧
    ∀ q ∈ pairs, q.1 < p.1 → a q.1 = a q.2

theorem bad_of_notLex (a : Nat → Bool) (pairs : List EdgePair)
    (ordered : InEdgeOrder pairs) (failed : ¬lexGood a pairs) : ∃ p, BadAt a pairs p := by
  induction pairs with
  | nil => exact False.elim (failed trivial)
  | cons head tail ih =>
    obtain ⟨x,y⟩ := head
    have order := List.pairwise_cons.mp ordered
    change ¬ ((a x = true ∧ a y = false) ∨ (a x = a y ∧ lexGood a tail)) at failed
    by_cases same : a x = a y
    · obtain ⟨p, hp, left, right, earlier⟩ := ih order.2 (fun h => failed (Or.inr ⟨same,h⟩))
      refine ⟨p, List.mem_cons_of_mem _ hp, left, right, ?_⟩
      intro q hq hless
      rcases List.mem_cons.mp hq with rfl | hq
      · exact same
      · exact earlier q hq hless
    · have flip : a x = false ∧ a y = true := by
        cases hx : a x <;> cases hy : a y <;> simp_all
      refine ⟨(x,y), by simp, flip.1, flip.2, ?_⟩
      intro q hq hless
      rcases List.mem_cons.mp hq with rfl | hq
      · exact False.elim (Nat.lt_irrefl _ hless)
      · exact False.elim (Nat.lt_asymm (order.1 q hq) hless)

theorem notLex_of_bad (a : Nat → Bool) (pairs : List EdgePair)
    (ordered : InEdgeOrder pairs) (p : EdgePair) (bad : BadAt a pairs p) : ¬lexGood a pairs := by
  induction pairs with
  | nil => simp [BadAt] at bad
  | cons head tail ih =>
    obtain ⟨x,y⟩ := head
    obtain ⟨hp,left,right,earlier⟩ := bad
    have order := List.pairwise_cons.mp ordered
    change ¬ ((a x = true ∧ a y = false) ∨ (a x = a y ∧ lexGood a tail))
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [left,right]
    · have same := earlier (x,y) (by simp) (order.1 p hp)
      intro good
      rcases good with ⟨positive, negative⟩ | ⟨_, remainder⟩
      · rw [positive,negative] at same
        contradiction
      · exact ih order.2 ⟨hp,left,right,fun q hq => earlier q (List.mem_cons_of_mem _ hq)⟩ remainder

/-- Every changed full comparison occurs in the shortened list in one of
the two orientations. Its representative must be at least as early. -/
def CoveredComparisons (a : Nat → Bool) (full short : List EdgePair) : Prop :=
  ∀ p ∈ full, a p.1 = a p.2 ∨
    ∃ q ∈ short, q.1 ≤ p.1 ∧ (p = q ∨ p = (q.2,q.1))

theorem lexGood_of_compressed (a : Nat → Bool) (full short : List EdgePair)
    (fullOrder : InEdgeOrder full) (shortOrder : InEdgeOrder short)
    (contained : ∀ p ∈ short, p ∈ full) (covered : CoveredComparisons a full short)
    (good : lexGood a full) : lexGood a short := by
  classical
  by_cases h : lexGood a short
  · exact h
  exfalso
  obtain ⟨p, hp, left, right, earlier⟩ := bad_of_notLex a short shortOrder h
  apply notLex_of_bad a full fullOrder p ?_ good
  refine ⟨contained p hp,left,right,?_⟩
  intro q hq hless
  rcases covered q hq with equal | ⟨p', hp', before, same | reverse⟩
  · exact equal
  · rw [same]
    exact earlier p' hp' (Nat.lt_of_le_of_lt before hless)
  · rw [reverse]
    exact (earlier p' hp' (Nat.lt_of_le_of_lt before hless)).symm

theorem wordRank_move (a moveWord : Nat → Bool) (move : Nat → Nat) (edges : List Nat)
    (h : ∀ e, moveWord e = a (move e)) : wordRank moveWord edges = wordRank a (edges.map move) := by
  induction edges with
  | nil => rfl
  | cons e es ih => simp [wordRank, h, ih]

theorem rankMaximum_exists (score : α → Nat) (candidates : List α) (nonempty : candidates ≠ []) :
    ∃ best ∈ candidates, ∀ x ∈ candidates, score x ≤ score best := by
  induction candidates with
  | nil => exact False.elim (nonempty rfl)
  | cons a rest ih =>
    by_cases h : rest = []
    · subst rest
      exact ⟨a, by simp, by simp⟩
    · obtain ⟨best, hb, greatest⟩ := ih h
      by_cases wins : score a ≤ score best
      · refine ⟨best, List.mem_cons_of_mem _ hb, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact wins
        · exact greatest x hx
      · refine ⟨a, by simp, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans (greatest x hx) (Nat.le_of_lt (Nat.lt_of_not_ge wins))

/-- One maximizer works for every move that stays within the same finite
family. The proof can be used before or after fixing the degree interval. -/
theorem simultaneous_lex (edges : List Nat) (candidates : List (Nat → Bool))
    (nonempty : candidates ≠ []) :
    ∃ best ∈ candidates, ∀ move : Nat → Nat, (fun e => best (move e)) ∈ candidates →
      lexGood best (edges.map (fun e => (e,move e))) := by
  obtain ⟨best, hb, greatest⟩ := rankMaximum_exists (fun a => wordRank a edges) candidates nonempty
  refine ⟨best, hb, ?_⟩
  intro move preserves
  apply (lexGood_iff_rank best _).2
  have h := greatest (fun e => best (move e)) preserves
  rw [wordRank_move best _ move edges (fun _ => rfl)] at h
  simpa only [List.map_map, Function.comp_def] using h

end RamseyCNF
