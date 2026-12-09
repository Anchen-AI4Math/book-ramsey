module
public import ArchivedEightCycleLeaf

@[expose] public section
open Std.Sat ArchivedEightCycle
namespace EightCycleEssential

/-- DIMACS rows 2, 14, 15 and the block beginning at 17, in archive order. -/
def select {α : Type} (xs : List α) : List α :=
  (xs.drop 1).take 1 ++ (xs.drop 13).take 2 ++ xs.drop 16

def essential (p q : Nat) (ys zs : List Nat) : List (CNF.Clause Nat) :=
  [[(p,true), (q,true)], positive ys, positive zs] ++ exclusions p ys ++ exclusions q zs

theorem essential_unsat (p q : Nat) (ys zs : List Nat) :
    (⟨(essential p q ys zs).toArray⟩ : CNF Nat).Unsat := by
  intro a
  cases h : (⟨(essential p q ys zs).toArray⟩ : CNF Nat).eval a with
  | false => rfl
  | true =>
    have sat : ∀ c ∈ essential p q ys zs, CNF.Clause.eval a c = true := by
      intro c hc
      exact Array.all_eq_true_iff_forall_mem.mp h c (by simpa using hc)
    have hp := blocked a p ys (sat _ (by simp [essential]))
      (fun c hc => sat c (by simp [essential, hc]))
    have hq := blocked a q zs (sat _ (by simp [essential]))
      (fun c hc => sat c (by simp [essential, hc]))
    have pivot := sat [(p,true), (q,true)] (by simp [essential])
    simp [hp, hq] at pivot

def idsAt (row : Nat) : List Nat := ((archivedRows[row]?).getD []).map Prod.fst

/-- The terms on the two sides reduce to the same list of literals. -/
theorem matches_archive :
    select archivedRows = essential 14617 15332 (idsAt 13) (idsAt 14) := by rfl

theorem selected_size : (select archivedRows).length = 137 := by decide +kernel

theorem selected_unsat : (⟨(select archivedRows).toArray⟩ : CNF Nat).Unsat := by
  rw [matches_archive]
  exact essential_unsat _ _ _ _

end EightCycleEssential
