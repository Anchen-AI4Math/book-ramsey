module

public import LeapsInBounds.Proofs.SevenLowNormalize
public import LeapsInBounds.Proofs.SevenLowGraphBridge
public import LeapsInBounds.Proofs.SevenLowArchiveCoverage

@[expose] public section

/-!
# From actual low vertices to the archive's canonical adjacency matrix

This composes the numbering of the actual graph, the already verified 15-bit
classification and the explicit classifier-to-archive permutation. All
permutations fix the distinguished slot 6.
-/

namespace LeapsInBounds.Proofs.SevenLowCanonical

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.SevenLowNormalize
open LeapsInBounds.Proofs.SevenLowCodes
open LeapsInBounds.Proofs.SevenLowGraphBridge
open LeapsInBounds.Proofs.SevenLowArchiveCoverage
open scoped BigOperators

/-- A range-list Boolean count, expressed as an integer sum on Fin n. -/
theorem range_count_int (n : Nat) (b : Nat → Bool) :
    ((List.range n).countP b : ℤ) =
      ∑ i : Fin n, if b i.val then (1 : ℤ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton,
      Nat.cast_add, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hb : b n = true <;> simp [hb]

def idx7 (i : Nat) : Fin 7 := ⟨i % 7, Nat.mod_lt _ (by decide)⟩

theorem idx7_val (i : Fin 7) : idx7 i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

variable {A : Fin 25 → Fin 25 → ℤ}

def adjFn (l : LowLabeling A) (i j : Nat) : Bool :=
  decide (A (l.e (idx7 i)).1 (l.e (idx7 j)).1 = 1)

/-- The special slot convention agrees with the actual graph, and the
min/max read of the stored edge agrees by symmetry. -/
theorem adjF_actual (h : Avoiding 2 9 A) (l : LowLabeling A)
    (i j : Fin 7) :
    adjF (adjFn l) i.val j.val = decide (A (l.e i).1 (l.e j).1 = 1) := by
  by_cases hij : i = j
  · subst j
    simp [adjF, h.loopless]
  · have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    by_cases hi : i = 6
    · subst i
      have hne' : (6 : Nat) ≠ j.val := by
        intro h'
        apply hij
        apply Fin.ext
        simpa using h'
      by_cases hj : j.val < 4 <;> simp [adjF, hne', l.root_adj, hj]
    · by_cases hj : j = 6
      · subst j
        have hi' : i.val ≠ 6 := fun he => hi (Fin.ext he)
        rw [h.symm (l.e i).1 (l.e 6).1]
        by_cases hv : i.val < 4 <;> simp [adjF, hi', l.root_adj, hv]
      · have hi' : i.val ≠ 6 := fun he => hi (Fin.ext he)
        have hj' : j.val ≠ 6 := fun he => hj (Fin.ext he)
        by_cases hs : i.val ≤ j.val
        · simp [adjF, hne, hi', hj', min_eq_left hs, max_eq_right hs,
            adjFn, idx7_val]
        · have hs' : j.val ≤ i.val := by omega
          simp only [adjF, if_neg hne, if_neg hi', if_neg hj',
            min_eq_right hs', max_eq_left hs', adjFn, idx7_val]
          rw [h.symm (l.e j).1 (l.e i).1]

theorem bit_as_int (h : Avoiding 2 9 A) (u v : Fin 25) :
    (if decide (A u v = 1) then (1 : ℤ) else 0) = A u v := by
  rcases h.binary u v with h0 | h1
  · simp [h0]
  · simp [h1]

theorem degF_actual (h : Avoiding 2 9 A) (l : LowLabeling A) (i : Fin 7) :
    (degF (adjFn l) i.val : ℤ) = ∑ j : Fin 7, A (l.e i).1 (l.e j).1 := by
  unfold degF
  rw [range_count_int]
  apply Finset.sum_congr rfl
  intro j _
  rw [adjF_actual h l]
  exact bit_as_int h _ _

theorem codegF_actual (h : Avoiding 2 9 A) (l : LowLabeling A) (i j : Fin 7) :
    (codegF (adjFn l) i.val j.val : ℤ) =
      ∑ k : Fin 7, A (l.e i).1 (l.e k).1 * A (l.e j).1 (l.e k).1 := by
  unfold codegF
  rw [range_count_int]
  apply Finset.sum_congr rfl
  intro k _
  rw [adjF_actual h l i k, adjF_actual h l j k]
  rcases h.binary (l.e i).1 (l.e k).1 with hi | hi
  · simp [hi]
  · rcases h.binary (l.e j).1 (l.e k).1 with hj | hj <;> simp [hi, hj]

/-- A numbering in exactly the graph convention used by lowMasks and
the seventy attachment witnesses, rather than the classifier's convention. -/
structure ArchiveLabeling (A : Fin 25 → Fin 25 → ℤ) where
  graph : Fin 3
  e : Fin 7 ≃ {u // u ∈ lowVertices A}
  root_degree : lowInc A (e 6).1 = 4
  ordinary_degree : ∀ i : Fin 7, i ≠ 6 → lowInc A (e i).1 = 3
  adj : ∀ i j : Fin 7,
    decide (A (e i).1 (e j).1 = 1) = archiveAdj graph.val i.val j.val

/-- Actual 109-edge graphs admit a canonical archive numbering of their low
part. This theorem has only the branch's mathematical premises. -/
theorem exists_archiveLabeling (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) : Nonempty (ArchiveLabeling A) := by
  obtain ⟨l⟩ := exists_lowLabeling h degrees count
  have hdeg : ∀ v, v < 7 → degF (adjFn l) v = if v = 6 then 4 else 3 := by
    intro v hv
    let i : Fin 7 := ⟨v, hv⟩
    have he := (degF_actual h l i).trans (numbered_low_degree l i)
    have hi : i = 6 ↔ v = 6 := by
      constructor
      · intro hh
        exact congrArg Fin.val hh
      · intro hh
        exact Fin.ext hh
    change (degF (adjFn l) v : ℤ) = _ at he
    by_cases hh : v = 6
    · have hi6 : i = 6 := hi.mpr hh
      simp [hi6, hh] at he ⊢
      omega
    · have hi6 : ¬ i = 6 := fun h => hh (hi.mp h)
      simp [hi6, hh] at he ⊢
      omega
  have hcodeg : ∀ i j, i < 7 → j < 7 → i < j → codegF (adjFn l) i j ≤ 2 := by
    intro i j hi hj hij
    let u : Fin 7 := ⟨i, hi⟩
    let v : Fin 7 := ⟨j, hj⟩
    have hne : u ≠ v := by
      intro he
      have hv := congrArg Fin.val he
      change i = j at hv
      omega
    have hh := numbered_low_codegree_le h degrees count l hne
    rw [← codegF_actual h l u v] at hh
    change (codegF (adjFn l) i j : ℤ) ≤ 2 at hh
    omega
  obtain ⟨k, p, hk, hp, hclass⟩ := exists_canonical_of_low_graph (adjFn l) hdeg hcodeg
  let c : Fin 3 := ⟨k, hk⟩
  let P := permEquiv p hp
  let Q := permEquiv (archivePull c) (archive_pull_mem c)
  have hP : P 6 = 6 := permEquiv_root _ _
  have hQ : Q 6 = 6 := permEquiv_root _ _
  let R := Q.trans P
  have hR : R 6 = 6 := by
    change P (Q 6) = 6
    rw [hQ, hP]
  let e := R.trans l.e
  refine ⟨⟨⟨archiveIndex c, archive_index_lt c⟩, e, ?_, ?_, ?_⟩⟩
  · change lowInc A (l.e (R 6)).1 = 4
    rw [hR]
    exact l.root_degree
  · intro i hi
    change lowInc A (l.e (R i)).1 = 3
    apply l.ordinary_degree
    intro he
    exact hi (R.injective (he.trans hR.symm))
  · intro i j
    have ha := hclass (Q i).val (Q i).isLt (Q j).val (Q j).isLt
    change adj7 (codeOf (adjFn l)) (P (Q i)).val (P (Q j)).val =
      canonAdj k (Q i).val (Q j).val at ha
    rw [adj7_codeOf_eq_adjF (adjFn l) (P (Q i)).isLt (P (Q j)).isLt,
      adjF_actual h l (P (Q i)) (P (Q j))] at ha
    exact ha.trans (archive_adjacency_match c i j)

end LeapsInBounds.Proofs.SevenLowCanonical
