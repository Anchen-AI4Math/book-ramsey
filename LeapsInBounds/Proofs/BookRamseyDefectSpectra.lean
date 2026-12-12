module

public import LeapsInBounds.Proofs.BookRamseyDefectCells
public import LeapsInBounds.Proofs.LabelFiberTransport
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {A : Fin 25 → Fin 25 → ℤ} {m : ℕ}

def spectrum (a : Fin m ≃ {u // u ∈ lowVertices A}) (t : ℕ) : ℤ :=
  ((Finset.univ \ lowVertices A).filter (fun u => lowMask a u = t)).card

def spectrumSum (n : ℕ) (p : ℕ → Bool) (f : ℕ → ℤ) : ℤ :=
  ∑ t ∈ Finset.range n, if p t then f t else 0

theorem lowMask_lt (a : Fin m ≃ {u // u ∈ lowVertices A}) (u : Fin 25) :
    lowMask a u < 2^m :=
  maskOfCond_lt m (fun j => if hj : j < m then decide (A (a ⟨j,hj⟩).1 u = 1) else false)

theorem spectrumSum_eq (a : Fin m ≃ {u // u ∈ lowVertices A}) (p : ℕ → Bool) :
    spectrumSum (2^m) p (spectrum a) =
    ∑ w ∈ Finset.univ \ lowVertices A, if p (lowMask a w) then (1 : ℤ) else 0 := by
  unfold spectrumSum spectrum
  simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (lowMask a w)]
  · simp
  · intro t _ hne
    simp [Ne.symm hne]
  · exact fun hn => False.elim (hn (Finset.mem_range.mpr (lowMask_lt a w)))

theorem spectrum_total (a : Fin m ≃ {u // u ∈ lowVertices A}) :
    spectrumSum (2^m) (fun _ => true) (spectrum a) = ((25 - m : ℕ) : ℤ) := by
  rw [spectrumSum_eq]
  simp [Finset.card_sdiff_of_subset (Finset.subset_univ (lowVertices A)), card_L_eq a]

theorem spectrum_degree (h : Avoiding 2 9 A)
    (a : Fin m ≃ {u // u ∈ lowVertices A}) (i : Fin m) :
    spectrumSum (2^m) (fun t => t.testBit i.val) (spectrum a) =
    8 - ∑ j, A (a i).1 (a j).1 := by
  obtain ⟨hd, hc⟩ := low_high_disjoint_cover A
  have e := Finset.sum_union hd (f := A (a i).1)
  rw [hc, sum_over_L a] at e
  have H := low_deg_eq_8 a i
  unfold deg at H
  rw [spectrumSum_eq]
  simp_rw [← lowMask_spec h a _ i]
  omega

theorem spectrum_pair (h : Avoiding 2 9 A)
    (a : Fin m ≃ {u // u ∈ lowVertices A}) (i j : Fin m) (hne : i ≠ j) :
    deficit 2 9 A (a i).1 (a j).1 = 2 - (∑ k, A (a i).1 (a k).1 * A (a j).1 (a k).1)
      - spectrumSum (2^m) (fun t => t.testBit i.val && t.testBit j.val) (spectrum a) := by
  obtain ⟨hd, hc⟩ := low_high_disjoint_cover A
  have hp := low_pair_deficit_formula h hd hc
    (fun he => hne (a.injective (Subtype.ext he))) (low_deg_eq_8 a i) (low_deg_eq_8 a j)
  rw [hp, sum_over_L a, spectrumSum_eq]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [lowMask_spec h a w i, lowMask_spec h a w j]
  cases (lowMask a w).testBit i.val <;> cases (lowMask a w).testBit j.val <;> simp

theorem low_budget (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (a : Fin m ≃ {u // u ∈ lowVertices A}) (i : Fin m) :
    (∑ j, deficit 2 9 A (a i).1 (a j).1) ≤ 1 - (m : ℤ) + 2 * (∑ j, A (a i).1 (a j).1) := by
  obtain ⟨hd, hc⟩ := low_high_disjoint_cover A
  have H := low_rem_mix_sum h degrees hd hc rfl (a i).2
  have hn : 0 ≤ ∑ w ∈ Finset.univ \ lowVertices A, deficit 2 9 A (a i).1 w :=
    Finset.sum_nonneg (fun _ _ => deficit_nonnegative h _ _)
  rw [card_L_eq a, sum_over_L a, sum_over_L a] at H
  omega

theorem low_degree_min (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (a : Fin m ≃ {u // u ∈ lowVertices A}) (i : Fin m) :
    (m : ℤ) ≤ 1 + 2 * (∑ j, A (a i).1 (a j).1) := by
  have H := low_budget h degrees a i
  have hn : 0 ≤ ∑ j, deficit 2 9 A (a i).1 (a j).1 :=
    Finset.sum_nonneg (fun _ _ => deficit_nonnegative h _ _)
  omega

def QModel.frequency (q : QModel) (t : ℕ) : ℤ :=
  (Finset.univ.filter (fun v : Fin q.n => q.M.getD v.val 0 = t)).card

/-- Transport the complete ordered mask list to high vertices. -/
theorem realize_of_spectrum (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (q : QModel) (hm : q.m = 3 ∨ q.m = 5) (hklen : q.K.length = q.m)
    (hmlen : q.M.length = q.n)
    (a : Fin q.m ≃ {u // u ∈ lowVertices A})
    (hk : ∀ i j : Fin q.m, A (a i).1 (a j).1 = if (q.K.getD i.val 0).testBit j.val then 1 else 0)
    (hb : ∀ v : Fin q.n, q.M.getD v.val 0 < 2^q.m)
    (hf : ∀ t < 2^q.m, q.frequency t = spectrum a t) :
    ∃ b : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}, RealizedQuot q A a b := by
  let f := fun v : Fin q.n => q.M.getD v.val 0
  let g := fun w : {u // u ∈ Finset.univ \ lowVertices A} => lowMask a w.val
  have ht (t : ℕ) : (Finset.univ.filter (fun v => f v = t)).card =
      (Finset.univ.filter (fun w => g w = t)).card := by
    have hs : ((Finset.univ.filter (fun w => g w = t)).card : ℤ) = spectrum a t := by
      unfold spectrum
      congr 1
      refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
      · intro w hw; exact Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩
      · exact fun _ _ _ _ he => Subtype.ext he
      · intro u hu
        exact ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩
    by_cases hl : t < 2^q.m
    · exact Int.ofNat_inj.mp ((hf t hl).trans hs.symm)
    · have hf' (v) : f v ≠ t := ne_of_lt ((hb v).trans_le (le_of_not_gt hl))
      have hg' (w) : g w ≠ t := ne_of_lt ((lowMask_lt a w.val).trans_le (le_of_not_gt hl))
      simp [hf', hg']
  obtain ⟨b, he⟩ := LabelFiberTransport.exists_equiv_of_fiber_counts f g ht
  refine ⟨b, hm, hklen, hmlen, h, degrees, hk, ?_⟩
  intro i v
  have hbv : lowMask a (b v).1 = q.M.getD v.val 0 := he v
  rw [lowMask_spec h a (b v).1 i, hbv]

end LeapsInBounds.Proofs.BookRamseyDefectQuotient

