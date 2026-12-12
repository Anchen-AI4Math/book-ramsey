module
public import LeapsInBounds.Proofs.BookRamseyDefectShapeTable
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


theorem wt (j) : bitCountN 6 (pattern j).val = 3 :=
  (show ∀ j, bitCountN 6 (pattern j).val = 3 by decide +kernel) j

theorem matrixGood : ∀ c z, bitCountN 6 (assigned c z).val = 2 ∨
    ∃ j, pattern j = assigned c z := by decide +kernel

theorem matrixPair : ∀ (c : Code) (i j : I), i ≠ j →
    (∑ z, bit (assigned c z) i * bit (assigned c z) j) = target i j := by
  decide +kernel

theorem matrixTurn : ∀ (c : Code) (z : Cell) (i : I),
    bit (assigned c z) (turn c i) = bit (rep (shape c) z) i := by
  decide +kernel

theorem turn_perm : ∀ (c : Code) (i j : I),
    (turn c i = turn c j → i = j) ∧ link (turn c i) (turn c j) = link i j := by
  decide +kernel

theorem pairID : ∀ m : Mask, bitCountN 6 m.val = 2 →
    ∃ i j : I, i ≠ j ∧ ∀ t : Mask, bitCountN 6 t.val = 2 →
      (if m = t then (1 : ℤ) else 0) = bit t i * bit t j := by decide +kernel

section Count
variable {α : Type} [DecidableEq α] (s : Finset α) (f : α → Mask)

def fibres (j : J) : ℤ := (s.filter fun z => pattern j = f z).card

theorem recover (hf : ∀ z ∈ s, bitCountN 6 (f z).val = 2 ∨ ∃ j, pattern j = f z)
    (m : Mask) (g : Mask → ℤ) (hg : ∀ t : Mask, bitCountN 6 t.val = 2 →
      (if m = t then (1 : ℤ) else 0) = g t) :
    ((s.filter fun z => m = f z).card : ℤ) =
      (∑ z ∈ s, g (f z)) + ∑ j, fibres s f j * ((if m = pattern j then 1 else 0) - g (pattern j)) := by
  let u (t) := (if m = t then (1 : ℤ) else 0) - g t
  have he (j : J) : fibres s f j * u (pattern j) =
      ∑ z ∈ s, if pattern j = f z then u (f z) else 0 := by
    rw [← Finset.sum_filter]
    have h₀ : fibres s f j * u (pattern j) =
        ∑ _z ∈ s.filter (fun z => pattern j = f z), u (pattern j) := by
      rw [Finset.sum_const,nsmul_eq_mul]; rfl
    rw [h₀]
    exact Finset.sum_congr rfl fun _ hz => congrArg u (Finset.mem_filter.mp hz).2
  change _ = _ + ∑ j, fibres s f j * u (pattern j)
  simp_rw [he]
  rw [Finset.sum_comm,← Finset.sum_add_distrib,Finset.card_filter,Nat.cast_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rcases hf z hz with h₂|⟨j,hj⟩
  · have hu : u (f z) = 0 := sub_eq_zero.mpr (hg _ h₂)
    simp [hu,← hg _ h₂]
  · rw [Finset.sum_eq_single j]
    · simp [hj,u]
    · intro i _ hi
      exact if_neg (fun he => hi (pinj (he.trans hj.symm)))
    · simp

end Count

variable {r : Mat}
namespace Ring6
variable (s : Ring6 r) (h : Frame r)
include h

theorem good (z) (hz : z ∈ S) :
    bitCountN 6 (s.mask z).val = 2 ∨ ∃ j, pattern j = s.mask z := by
  by_cases he : ct r z E = 3
  · exact Or.inr (s.shape h (Finset.mem_filter.mpr ⟨hz,he⟩))
  have := s.size h z
  have := h.single hz
  left
  omega

theorem high_counts (j) : fibres S s.mask j = s.freq j := by
  have he : S.filter (fun z => pattern j = s.mask z) =
      (H r).filter (fun z => pattern j = s.mask z) := by
    ext z
    simp only [H,Finset.mem_filter]
    refine ⟨fun ⟨hz,hm⟩ => ⟨⟨hz,?_⟩,hm⟩,fun h' => ⟨h'.1.1,h'.2⟩⟩
    rw [← s.size h,← hm,wt]
    rfl
  unfold fibres freq
  rw [he]

theorem equal (c : Code) (hc : s.freq = expected c) (m : Mask) :
    (Finset.univ.filter fun z => assigned c z = m).card =
      (S.filter fun z => s.mask z = m).card := by
  have hm : ∃ g : Mask → ℤ, (∀ t : Mask, bitCountN 6 t.val = 2 →
      (if m = t then (1 : ℤ) else 0) = g t) ∧
      (∑ z, g (assigned c z)) = ∑ z ∈ S, g (s.mask z) := by
    by_cases hn : bitCountN 6 m.val = 2
    · obtain ⟨i,j,hij,hg⟩ := pairID m hn
      exact ⟨fun t => bit t i * bit t j,hg,(matrixPair c i j hij).trans (s.dot h i j hij).symm⟩
    · exact ⟨fun _ => 0,fun t ht => if_neg fun (he : m = t) => hn (he.symm ▸ ht),by simp⟩
  obtain ⟨g,hg,hm⟩ := hm
  have he : fibres S s.mask = fibres Finset.univ (assigned c) := (funext (s.high_counts h)).trans hc
  have eq : ((Finset.univ.filter fun z => m = assigned c z).card : ℤ) =
      ((S.filter fun z => m = s.mask z).card : ℤ) := by
    rw [recover _ _ (fun z _ => matrixGood c z) _ g hg,recover _ _ (s.good h) _ g hg,hm,he]
  simp only [eq_comm (a := m)] at eq
  exact_mod_cast eq

end Ring6
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor
