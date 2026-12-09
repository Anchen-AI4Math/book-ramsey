module

public import Std.Tactic.BVDecide.LRAT.Checker
import Init.Omega

public section

open Std.Sat
open Std.Tactic.BVDecide

namespace LeapsInBounds.BookRamsey.Certificate

/-- A graph-side encoder can establish satisfaction one clause at a time. -/
theorem sat_iff_clauses (f : CNF Nat) (a : Nat → Bool) :
    f.Sat a ↔ ∀ c ∈ f.clauses, CNF.Clause.eval a c = true :=
  Array.all_eq_true_iff_forall_mem

/-- An encoder may choose a labelling and any auxiliary Boolean values. -/
theorem excludes_of_unsat {P : Prop} {f : CNF Nat}
    (encode : P → ∃ a, f.Sat a) (refuted : f.Unsat) : ¬ P := by
  intro h
  obtain ⟨a, ha⟩ := encode h
  have htrue : f.eval a = true := ha
  have hfalse : f.eval a = false := refuted a
  rw [hfalse] at htrue
  contradiction

theorem excludes_of_lrat {P : Prop} {f : CNF Nat} {p : Array LRAT.IntAction}
    (encode : P → ∃ a, f.Sat a) (checked : LRAT.check p f = true) : ¬ P :=
  excludes_of_unsat encode (LRAT.check_sound p f checked)

/-- Each member of a covering family has an independently refuted formula. -/
theorem excludes_cover_of_unsat {I : Type u} {P : Prop}
    (formula : I → CNF Nat)
    (encode : P → ∃ i a, (formula i).Sat a)
    (refuted : ∀ i, (formula i).Unsat) : ¬ P := by
  intro h
  obtain ⟨i, a, ha⟩ := encode h
  exact excludes_of_unsat (P := (formula i).Sat a)
    (fun hsat => ⟨a, hsat⟩) (refuted i) ha

theorem excludes_cover {I : Type u} {P : Prop}
    (formula : I → CNF Nat) (proof : I → Array LRAT.IntAction)
    (encode : P → ∃ i a, (formula i).Sat a)
    (checked : ∀ i, LRAT.check (proof i) (formula i) = true) : ¬ P :=
  excludes_cover_of_unsat formula encode (fun i => LRAT.check_sound _ _ (checked i))

/-- Endpoints in the order of the six independently replayed leaves. -/
@[expose] def degreeTenInterval : Fin 6 → Nat × Nat
  | 0 => (1, 4)
  | 1 => (5, 9)
  | 2 => (10, 12)
  | 3 => (13, 15)
  | 4 => (16, 20)
  | _ => (21, 25)

abbrev InDegreeTenInterval (i : Fin 6) (n : Nat) : Prop :=
  (degreeTenInterval i).1 ≤ n ∧ n ≤ (degreeTenInterval i).2

@[expose] def degreeTenLeaf (n : Nat) : Fin 6 :=
  if n ≤ 4 then 0 else if n ≤ 9 then 1 else if n ≤ 12 then 2
  else if n ≤ 15 then 3 else if n ≤ 20 then 4 else 5

private theorem interval_table :
    ∀ d : Fin 25, ∀ i : Fin 6,
      InDegreeTenInterval i (d.val + 1) ↔ i = degreeTenLeaf (d.val + 1) := by
  decide

/-- For every possible positive count, precisely its designated leaf contains it. -/
theorem degreeTen_partition {n : Nat} (lower : 1 ≤ n) (upper : n ≤ 25) (i : Fin 6) :
    InDegreeTenInterval i n ↔ i = degreeTenLeaf n := by
  let d : Fin 25 := ⟨n - 1, by omega⟩
  have hd : d.val + 1 = n := by
    change n - 1 + 1 = n
    omega
  simpa only [hd] using interval_table d i

/-- Exclude feasible graphs with maximum red degree ten, once the caller
    supplies the graph-to-CNF implications and six formal refutations.
    The count includes the labelled degree-ten root. -/
theorem excludes_degreeTen_of_unsat {Graph : Type u} (feasible : Graph → Prop)
    (count : Graph → Nat) (formula : Fin 6 → CNF Nat)
    (bounds : ∀ g, feasible g → 1 ≤ count g ∧ count g ≤ 25)
    (encode : ∀ g, feasible g → ∀ i, InDegreeTenInterval i (count g) →
      ∃ a, ∀ c ∈ (formula i).clauses, CNF.Clause.eval a c = true)
    (refuted : ∀ i, (formula i).Unsat) :
    ∀ g, ¬ feasible g := by
  intro g
  apply excludes_cover_of_unsat formula _ refuted
  intro hg
  obtain ⟨lo, hi⟩ := bounds g hg
  let i := degreeTenLeaf (count g)
  have member : InDegreeTenInterval i (count g) :=
    (degreeTen_partition lo hi i).mpr rfl
  obtain ⟨a, ha⟩ := encode g hg i member
  exact ⟨i, a, (sat_iff_clauses _ _).mpr ha⟩

theorem excludes_degreeTen {Graph : Type u} (feasible : Graph → Prop)
    (count : Graph → Nat) (formula : Fin 6 → CNF Nat)
    (proof : Fin 6 → Array LRAT.IntAction)
    (bounds : ∀ g, feasible g → 1 ≤ count g ∧ count g ≤ 25)
    (encode : ∀ g, feasible g → ∀ i, InDegreeTenInterval i (count g) →
      ∃ a, ∀ c ∈ (formula i).clauses, CNF.Clause.eval a c = true)
    (checked : ∀ i, LRAT.check (proof i) (formula i) = true) :
    ∀ g, ¬ feasible g :=
  excludes_degreeTen_of_unsat feasible count formula bounds encode
    (fun i => LRAT.check_sound _ _ (checked i))

end LeapsInBounds.BookRamsey.Certificate
