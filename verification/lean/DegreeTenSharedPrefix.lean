import BookRamseyCertificate
import RamseyLexIntervalCNF

open Std.Sat
open RamseyCNF
open LeapsInBounds.BookRamsey.Certificate

namespace LeapsInBounds.BookRamsey.DegreeTenRange

/-- Lean numbers DIMACS variable 1 as 0. The common block uses IDs below this cutoff. -/
def cutoff : Nat := 94932

/-- The root has its own forced flag. These are the other 24 flags. -/
def flags : List (Literal Nat) := (List.range 24).map (fun i => (83433 + i, true))

inductive Key where
  | old (id : Nat)
  | upper (pos threshold : Nat)
  | lower (pos threshold : Nat)
deriving DecidableEq, Repr

def liftOld (lit : Literal Nat) : Literal Key := (.old lit.1, lit.2)

def value (base : Nat → Bool) : Key → Bool
  | .old id => base id
  | .upper pos t => countBit base (flags.take pos) t
  | .lower pos t => countBit base ((flags.map negate).take pos) t

theorem count_old (base : Nat → Bool) (xs : List (Literal Nat)) :
    trueCount (value base) (xs.map liftOld) = trueCount base xs := by
  simp only [trueCount, List.countP_map]
  rfl

private theorem bit_old (base : Nat → Bool) (xs : List (Literal Nat)) (pos t : Nat) :
    countBit (value base) ((xs.map liftOld).take pos) t = countBit base (xs.take pos) t := by
  rw [← List.map_take]
  simp only [countBit, count_old]

def template (i : Fin 6) : List (CNF.Clause Key) :=
  let bounds := degreeTenInterval i
  intervalClauses Key.upper Key.lower (flags.map liftOld) (bounds.1-1) (bounds.2-1)

theorem template_model (base : Nat → Bool) (i : Fin 6)
    (inside : InDegreeTenInterval i (1 + trueCount base flags)) :
    (⟨(template i).toArray⟩ : CNF Key).Sat (value base) := by
  obtain ⟨lower, upper⟩ := inside
  apply intervalClauses_sat
  · rw [count_old]
    omega
  · rw [count_old]
    omega
  · intro j t _ _ _ _
    exact (bit_old base flags j t).symm
  · intro j t _ _ _ _
    have eq : (flags.map liftOld).map negate = (flags.map negate).map liftOld := by
      simp only [List.map_map]
      rfl
    rw [eq]
    exact (bit_old base (flags.map negate) j t).symm

/-- Each interval gets its own fresh-variable dictionary above the shared cutoff. -/
def decode (newKeys : Array Key) (id : Nat) : Key :=
  if id < cutoff then .old id else newKeys[id-cutoff]?.getD (.old id)

def mapped (d : Array Key) (cs : List (CNF.Clause Nat)) : List (CNF.Clause Key) :=
  cs.map (CNF.Clause.relabel (decode d))

/-- Compose a short archive slice with the already verified remainder. -/
theorem mapped_append_slice (d : Array Key) (head tail : List (CNF.Clause Nat))
    (target : List (CNF.Clause Key)) (offset size : Nat)
    (first : mapped d head = (target.drop offset).take size)
    (rest : mapped d tail = target.drop (offset + size)) :
    mapped d (head ++ tail) = target.drop offset := by
  unfold mapped at *
  rw [List.map_append, first, rest, ← List.drop_drop]
  exact List.take_append_drop _ _

theorem extend_model_with {common : CNF Nat} (base : Nat → Bool) (i : Fin 6)
    (rename : Nat → Key) (fixes : ∀ v, v < cutoff → rename v = .old v)
    (cs : List (CNF.Clause Nat))
    (old : ∀ v, common.VarMem v → v < cutoff) (hs : common.Sat base)
    (inside : InDegreeTenInterval i (1 + trueCount base flags))
    (decoded : cs.map (CNF.Clause.relabel rename) = template i) :
    ∃ a, (common ++ (⟨cs.toArray⟩ : CNF Nat)).Sat a := by
  let a := value base ∘ rename
  have commonSat : common.Sat a := by
    change common.eval a = true
    rw [CNF.eval_congr a base common (fun v hv => by
      simp [a, fixes v (old v hv), value])]
    exact hs
  have suffixSat : (⟨cs.toArray⟩ : CNF Nat).Sat a := by
    apply (cnfList_sat_iff _ _).2
    intro c hc
    have hmem : CNF.Clause.relabel rename c ∈ template i := by
      rw [← decoded]
      exact List.mem_map.mpr ⟨c, hc, rfl⟩
    have h := (cnfList_sat_iff _ _).1 (template_model base i inside) _ hmem
    simpa only [clauseSat, CNF.Clause.eval_relabel, a] using h
  refine ⟨a, ?_⟩
  change (common ++ (⟨cs.toArray⟩ : CNF Nat)).eval a = true
  rw [CNF.eval_append, show common.eval a = true from commonSat,
      show (⟨cs.toArray⟩ : CNF Nat).eval a = true from suffixSat]
  rfl

theorem extend_model {common : CNF Nat} (base : Nat → Bool) (i : Fin 6)
    (d : Array Key) (cs : List (CNF.Clause Nat))
    (old : ∀ v, common.VarMem v → v < cutoff) (hs : common.Sat base)
    (inside : InDegreeTenInterval i (1 + trueCount base flags))
    (decoded : mapped d cs = template i) :
    ∃ a, (common ++ (⟨cs.toArray⟩ : CNF Nat)).Sat a :=
  extend_model_with base i (decode d) (fun v hv => by simp [decode, hv]) cs old hs inside decoded

/-- Six proofs for the numbered CNFs refute the common formula. Choosing a leaf uses
    only the 24 Boolean degree flags, so this inference needs no graph hypotheses. -/
theorem common_unsat_of_renamings (common : CNF Nat) (rename : Fin 6 → Nat → Key)
    (fixes : ∀ i v, v < cutoff → rename i v = .old v)
    (suffix : Fin 6 → List (CNF.Clause Nat))
    (old : ∀ v, common.VarMem v → v < cutoff)
    (decoded : ∀ i, (suffix i).map (CNF.Clause.relabel (rename i)) = template i)
    (refuted : ∀ i, (common ++ (⟨(suffix i).toArray⟩ : CNF Nat)).Unsat) :
    common.Unsat := by
  intro base
  cases hs : common.eval base with
  | false => rfl
  | true =>
    apply False.elim
    apply (excludes_cover_of_unsat (P := common.Sat base)
      (fun i => common ++ (⟨(suffix i).toArray⟩ : CNF Nat)) ?_ refuted) hs
    intro sat
    have length : trueCount base flags ≤ 24 := by
      have h := List.countP_le_length (p := literalTrue base) (l := flags)
      simpa [trueCount, flags] using h
    let i := degreeTenLeaf (1 + trueCount base flags)
    have inside : InDegreeTenInterval i (1 + trueCount base flags) :=
      (degreeTen_partition (by omega) (by omega) i).mpr rfl
    obtain ⟨a, ha⟩ := extend_model_with base i (rename i) (fixes i) (suffix i) old sat inside (decoded i)
    exact ⟨i, a, ha⟩

theorem common_unsat_of_six (common : CNF Nat) (keys : Fin 6 → Array Key)
    (suffix : Fin 6 → List (CNF.Clause Nat))
    (old : ∀ v, common.VarMem v → v < cutoff)
    (decoded : ∀ i, mapped (keys i) (suffix i) = template i)
    (refuted : ∀ i, (common ++ (⟨(suffix i).toArray⟩ : CNF Nat)).Unsat) :
    common.Unsat :=
  common_unsat_of_renamings common (fun i => decode (keys i))
    (fun _ v hv => by simp [decode, hv]) suffix old decoded refuted

#print axioms common_unsat_of_six

end LeapsInBounds.BookRamsey.DegreeTenRange
