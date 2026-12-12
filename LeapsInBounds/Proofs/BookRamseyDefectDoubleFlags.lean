module
public import LeapsInBounds.Proofs.BookRamseyDefectDoubleSite
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


open LeapsInBounds.Proofs.DoubleProjection

variable {r d : Mat}
namespace Site

variable (s : Site r) (h : Frame r d)

theorem lowBound (i j : ℕ) (hij : i < j) (hj : j < 14) :
    (low i j : ℤ) ≤ common (s.point i) (s.point j) := by
  unfold common
  rw [s.label,s.label]
  exact (show ∀ i j : Fin 14, i.val < j.val →
    (low i.val j.val : ℤ) ≤ (bitCountN p.m (tag i.val &&& tag j.val) : ℤ)
    by decide +kernel) ⟨i,by omega⟩ ⟨j,hj⟩ hij

include h

theorem links (i : ℕ) (hi : i < 14) :
    flags r (s.point i) = (anchor 0 i,anchor 1 i) := by
  by_cases h₀ : i = 0
  · subst i
    change flags r X = (false,false)
    simp [flags,h.loop,h.sym Y X,h.xbounds.1]
  by_cases h₁ : i = 1
  · subst i
    change flags r Y = (false,false)
    simp [flags,h.loop,h.xbounds.1]
  by_cases h₂ : i < 8
  · rw [point,if_neg h₀,if_neg h₁,if_pos h₂,s.he]
    exact (show ∀ i : Fin 8, 2 ≤ i.val → patternE false (ei i.val) =
        (anchor 0 i.val, anchor 1 i.val) by decide +kernel) ⟨i,h₂⟩ (show 2 ≤ i by omega)
  by_cases h₃ : i < 11
  · have hx := s.first i (by omega) h₃
    obtain ⟨hs,hx'⟩ := Finset.mem_filter.mp hx
    have hy : r Y (s.point i) ≠ 1 :=
      fun h' => Finset.disjoint_left.mp h.disjointF hx (Finset.mem_filter.mpr ⟨hs,h'⟩)
    simp [flags,hx',hy,anchor,show 8 ≤ i by omega,show ¬i ≤ 5 by omega,show i ≤ 10 by omega,
      show ¬i ≤ 7 by omega,show ¬11 ≤ i by omega]
  have hy := s.last i (by omega)
  obtain ⟨hs,hy'⟩ := Finset.mem_filter.mp hy
  have hx : r X (s.point i) ≠ 1 :=
    fun h' => Finset.disjoint_left.mp h.disjointF (Finset.mem_filter.mpr ⟨hs,h'⟩) hy
  simp [flags,hx,hy',anchor,show 11 ≤ i by omega,show ¬i ≤ 5 by omega,show ¬i ≤ 10 by omega,
    show ¬i ≤ 7 by omega,show i ≤ 13 by omega]

theorem xrow (i) (hi : i < 14) : r X (s.point i) = if anchor 0 i then 1 else 0 := by
  have he := congrArg Prod.fst (s.links h i hi)
  change decide (r X (s.point i) = 1) = anchor 0 i at he
  simp only [← he,decide_eq_true_eq]
  split <;> have := h.bit X (s.point i) <;> omega

theorem yrow (i) (hi : i < 14) : r Y (s.point i) = if anchor 1 i then 1 else 0 := by
  have he := congrArg Prod.snd (s.links h i hi)
  change decide (r Y (s.point i) = 1) = anchor 1 i at he
  simp only [← he,decide_eq_true_eq]
  split <;> have := h.bit Y (s.point i) <;> omega

theorem fixed (i j : ℕ) (hij : i ≤ j) (hj : j < 14) :
    (forced i j = true → s.tab i j = 1) ∧ (forbidden i j = true → s.tab i j = 0) := by
  have hi : i < 14 := by omega
  constructor
  · intro hf
    simp only [forced,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hf
    rcases hf with (⟨hk,ha⟩|⟨he,hj'⟩)|⟨he,hj'⟩
    · have hk' : i = 0 ∨ i = 1 := by omega
      rcases hk' with rfl|rfl
      · exact (s.xrow h j hj).trans (if_pos ha)
      · exact (s.yrow h j hj).trans (if_pos ha)
    · have hs : s.point j ∈ tight r X := by
        refine Finset.mem_filter.mpr ⟨s.first j (by omega) (by omega),?_⟩
        rw [common,s.label]
        rcases hj' with rfl|rfl <;> decide +kernel
      rw [tab,h.sym]
      apply (h.tightRow inX hs).2.2.2 _ (s.empty i (by omega) (by omega))
      rw [s.xrow h i hi]
      rcases he with rfl|rfl <;> decide +kernel
    · have hs : s.point j ∈ tight r Y := by
        refine Finset.mem_filter.mpr ⟨s.last j (by omega),?_⟩
        rw [common,s.label]
        rcases hj' with rfl|rfl <;> decide +kernel
      rw [tab,h.sym]
      apply (h.tightRow inY hs).2.2.2 _ (s.empty i (by omega) (by omega))
      rw [s.yrow h i hi]
      rcases he with rfl|rfl <;> decide +kernel
  · intro hf
    simp only [forbidden,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hf
    rcases hf with ((he|⟨hk,ha⟩)|⟨hl,hu⟩)|hv
    · subst j; exact h.loop _
    · have hk' : i = 0 ∨ i = 1 := by omega
      rcases hk' with rfl|rfl
      · exact (s.xrow h j hj).trans (if_neg (by simp_all))
      · exact (s.yrow h j hj).trans (if_neg (by simp_all))
    · exact h.independent inX (s.first i hl (by omega)) (s.first j (by omega) (by omega))
    · exact h.independent inY (s.last i hv) (s.last j (by omega))

end Site
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles
