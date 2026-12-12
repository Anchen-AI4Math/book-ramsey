module
public import LeapsInBounds.Proofs.BookRamseyDefectDoubleFlags
public import LeapsInBounds.Proofs.BookRamseyDefectDoubleCert
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


open LeapsInBounds.Proofs.DoubleProjection

variable {r d : Mat}
namespace Site
variable (s : Site r) (h : Frame r d)
include h

theorem row (i) (hi : 2 ≤ i) (hj : i < 14) :
    (need i : ℤ) ≤ ∑ z ∈ Finset.range 6, s.tab i (z+2) := by
  unfold tab
  rw [s.eSum6]
  by_cases hi' : i < 8
  · have H := h.lowerE (s.empty i hi hi')
    rw [ctP,h.sym _ X,h.sym _ Y,s.xrow h i hj,s.yrow h i hj] at H
    have he : ∀ i : Fin 8, 2 ≤ i.val → (need i.val : ℤ) =
        (if anchor 0 i.val then 1 else 0) + (if anchor 1 i.val then 1 else 0) := by decide +kernel
    rw [he ⟨i,hi'⟩ hi]
    exact H
  rw [show need i = 3 by simp [need,show i ≥ 8 by omega]]
  by_cases hu : i < 11
  · exact (h.linked inX (s.first i (by omega) hu)).1
  · exact (h.linked inY (s.last i (by omega))).1

theorem two (i j) (hi : i < j) (hj : j < 14) :
    2*s.tab i j + low i j + (∑ z ∈ Finset.range 14, s.tab i z * s.tab j z) ≤ 4 := by
  have hd := s.inj h
  have hn : s.point i ≠ s.point j := fun he =>
    (ne_of_lt hi) (hd (Finset.mem_range.mpr (hi.trans hj)) (Finset.mem_range.mpr hj) he)
  have hu := h.pair (s.point i) (s.point j) hn
  have hc := s.lowBound i j hi hj
  have hs := s.sum_le h (fun z => r (s.point i) z * r (s.point j) z)
    (fun _ => mul_nonneg (h.nnr _ _) (h.nnr _ _))
  have := h.nn (s.point i) (s.point j)
  unfold dot at hu
  unfold tab
  omega

end Site

theorem exclude {A : Fin 25 → Fin 25 → ℤ}
    (a : Fin p.m ≃ {u // u ∈ lowVertices A})
    (b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot p A a b := by
  intro hr
  have h := actual hr
  obtain ⟨s⟩ := h.site
  have H : Feasible s.tab :=
    ⟨fun _ _ => h.bit _ _, fun _ _ => h.sym _ _,s.fixed h,s.row h,s.two h,
      realMoment hr s.point (s.inj h) s.deg⟩
  exact H.laws.close

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
variable {A : Fin 25 → Fin 25 → ℤ}

def threeRemaining : List ThreeCase :=
  [threeCases[0],threeCases[5],threeCases[6]]

theorem cover_111_three (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 111) :
    ∃ c ∈ threeRemaining, ∃ (a : Fin c.model.m ≃ {u // u ∈ lowVertices A})
      (b : Fin c.model.n ≃ {u // u ∈ Finset.univ \ lowVertices A}),
      RealizedQuot c.model A a b ∧ (rootLabels c.model).Pairwise (· < ·) := by
  obtain ⟨c,hc,a,b,hr,hs⟩ := cover_111_four h d edges
  refine ⟨c,?_,a,b,hr,hs⟩
  have hne : c ≠ threeCases[4] := by
    intro he
    subst c
    exact Doubles.exclude a b hr
  simp only [fourCases, threeRemaining, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  tauto

end LeapsInBounds.Proofs.BookRamseyDefectQuotient

