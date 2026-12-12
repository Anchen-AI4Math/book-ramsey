module
public import LeapsInBounds.Proofs.BookRamseyDefectProjection
public import LeapsInBounds.Proofs.BookRamseyDefectCommon3

@[expose] public section
namespace LeapsInBounds.Proofs.DoubleProjection
open LeapsInBounds.Proofs.IncidenceCuts
open LeapsInBounds.Proofs.BookRamseyDefectQuotient

abbrev Grid := Nat → Nat → ℤ

/-- Conditions on a quotient projected to the fourteen distinguished cells. -/
structure Feasible (t : Grid) : Prop where
  bit : ∀ i j, t i j = 0 ∨ t i j = 1
  sym : ∀ i j, t i j = t j i
  fix : ∀ i j, i ≤ j → j < 14 →
    (forced i j = true → t i j = 1) ∧ (forbidden i j = true → t i j = 0)
  row : ∀ i, 2 ≤ i → i < 14 → (need i : ℤ) ≤ ∑ z ∈ Finset.range 6, t i (z+2)
  two : ∀ i j, i < j → j < 14 → 2*t i j + low i j +
      (∑ z ∈ Finset.range 14, t i z * t j z) ≤ 4
  many : ∀ U : Finset Nat, (∀ i ∈ U, 2 ≤ i ∧ i < 14) →
    2*(∑ i ∈ U, (degree i : ℤ)) + 2*(∑ i ∈ U, ∑ j ∈ U, t i j) +
      (∑ z ∈ Finset.range 14, residual 1 (∑ i ∈ U, t i z)) ≤
      4*(U.card : ℤ)*(U.card-1 : ℕ) + 44

def bits (t : Grid) (n : Nat) := decide (t (n/14) (n%14) = 1)

theorem sum_total (f : Nat → Nat) (n) :
    (total f n : ℤ) = ∑ i ∈ Finset.range n, (f i : ℤ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Nat.cast_add,ih,Finset.sum_range_succ]

theorem loss_le (l u : Nat) (z : ℤ) (hl : (l : ℤ) ≤ z) (hu : z ≤ (u : ℤ)) :
    (loss l u : ℤ) ≤ residual 1 z := by
  unfold loss
  by_cases h : u = 0
  · have hz : z = 0 := by omega
    rw [h,hz,if_pos (by decide)]
    decide
  simp only [beq_iff_eq,h,↓reduceIte]
  by_cases hs : l ≤ 2
  · rw [show l-2 = 0 by omega,mul_zero,Nat.cast_zero]
    exact residual_nn _ _
  rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ l by omega),Nat.cast_sub (show 2 ≤ l by omega)]
  unfold BookRamseyDefectQuotient.residual
  exact mul_le_mul (by omega) (by omega) (by omega) (by omega)

namespace Feasible
variable {t : Grid} (h : Feasible t)
include h

theorem atBit (i j : Nat) (hi : i < 14) (hj : j < 14) :
    bits t (index i j) = true ↔ t i j = 1 := by
  unfold bits index
  rw [decide_eq_true_eq,show (14 * min i j + max i j) / 14 = min i j by omega,
      show (14 * min i j + max i j) % 14 = max i j by omega]
  rcases le_total i j with a|a
  · rw [min_eq_left a,max_eq_right a]
  · rw [min_eq_right a,max_eq_left a,h.sym j i]

theorem box {a b} (hs : Fits (bits t) a b) {i j} (hi : i < 14) (hj : j < 14) :
    (red a i j : ℤ) ≤ t i j ∧ t i j ≤ (possible b i j : ℤ) := by
  have hp := h.fix (min i j) (max i j) (by omega) (by omega)
  have he : t (min i j) (max i j) = t i j := by
    rcases le_total i j with e|e
    · rw [min_eq_left e,max_eq_right e]
    · rw [min_eq_right e,max_eq_left e,h.sym j i]
  rw [he] at hp
  have hb := h.bit i j
  constructor
  · unfold red
    split
    · rename_i hw
      rcases Bool.or_eq_true_iff.mp hw with e|e
      · rw [(h.atBit i j hi hj).mp (hs.1 _ e)]; omega
      · rw [hp.1 e]; omega
    · omega
  · unfold possible
    split
    · rename_i hw
      rcases Bool.or_eq_true_iff.mp hw with e|e
      · have hn : t i j ≠ 1 := fun ht => by
          have := (h.atBit i j hi hj).mpr ht
          rw [hs.2 _ e] at this
          contradiction
        omega
      · rw [hp.2 e]; omega
    · omega

theorem ofRow {b} (i : Nat) (hw : rowBad b i = true) : Cut (bits t) 0 b := by
  intro hs
  simp only [rowBad,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨hi,hj⟩,hc⟩ := hw
  have hd := le_trans (h.row i hi hj) (Finset.sum_le_sum (fun z hz =>
    (h.box hs hj (show z+2 < 14 from by have := Finset.mem_range.mp hz; omega)).2))
  rw [← sum_total (fun z => possible b i (z+2))] at hd
  omega

theorem ofPair {a} (i j : Nat) (hw : pairBad a i j = true) : Cut (bits t) a 0 := by
  intro hs
  simp only [pairBad,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨hi,hj⟩,hc⟩ := hw
  have hx := h.two i j hi hj
  have h₁ : i < 14 := by omega
  have he := (h.box hs h₁ hj).1
  have hd : (total (fun z => red a i z * red a j z) 14 : ℤ) ≤
      ∑ z ∈ Finset.range 14, t i z * t j z := by
    rw [sum_total]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz' := Finset.mem_range.mp hz
    rw [Nat.cast_mul]
    exact mul_le_mul (h.box hs h₁ hz').1 (h.box hs hj hz').1
      (Int.natCast_nonneg _) (by have := h.bit i z; omega)
  omega

theorem ofMany {a b} (w : List Nat) (hw : momentBad a b w = true) : Cut (bits t) a b := by
  intro hs
  simp only [momentBad,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hw
  obtain ⟨⟨hi,hj⟩,hc⟩ := hw
  have mem (i) (h' : i ∈ w.toFinset) : 2 ≤ i ∧ i < 14 := hi i (List.mem_toFinset.mp h')
  have hx := h.many w.toFinset mem
  have h₁ : (inside a w : ℤ) ≤ ∑ i ∈ w.toFinset, ∑ j ∈ w.toFinset, t i j := by
    unfold inside
    rw [← List.sum_toFinset _ hj,Nat.cast_sum]
    refine Finset.sum_le_sum fun i h' => ?_
    rw [← List.sum_toFinset _ hj,Nat.cast_sum]
    exact Finset.sum_le_sum fun j h'' => (h.box hs (mem i h').2 (mem j h'').2).1
  have h₂ : (total (floorAt a b w) 14 : ℤ) ≤
      ∑ z ∈ Finset.range 14, residual 1 (∑ i ∈ w.toFinset, t i z) := by
    rw [sum_total]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz' := Finset.mem_range.mp hz
    apply loss_le
    · rw [← List.sum_toFinset _ hj,Nat.cast_sum]
      exact Finset.sum_le_sum fun i h' => (h.box hs (mem i h').2 hz').1
    · rw [← List.sum_toFinset _ hj,Nat.cast_sum]
      exact Finset.sum_le_sum fun i h' => (h.box hs (mem i h').2 hz').2
  have h₃ : ((w.map degree).sum : ℤ) = ∑ i ∈ w.toFinset, (degree i : ℤ) := by
    rw [← List.sum_toFinset _ hj,Nat.cast_sum]
  rw [List.toFinset_card_of_nodup hj,← h₃] at hx
  have hk := (Nat.cast_lt (α := ℤ)).mpr hc
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hk
  omega

theorem laws : Laws (bits t) := ⟨h.ofRow,h.ofPair,h.ofMany⟩

end Feasible
end LeapsInBounds.Proofs.DoubleProjection
