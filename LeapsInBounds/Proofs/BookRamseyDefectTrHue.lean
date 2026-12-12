module
public import LeapsInBounds.Proofs.BookRamseyDefectTrPrune
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


/-- Name the single attachment colour by the unique pivot *missing*
the colour. This gives a common numbering even when the three original
pivots were reordered in the layout. -/
def band (i : V) := S.filter fun x => common x i = 0

theorem hueBand : ∀ i ∈ P, ∃ c, band i = hue c := by decide +kernel

theorem hasBand : ∀ x ∈ S, ∃ i ∈ P, x ∈ band i := by decide +kernel

theorem bandEq : ∀ i ∈ P, ∀ j ∈ P, ∀ x ∈ band i, ∀ y ∈ band j,
    common x y = spike i j := by decide +kernel

theorem bandHit : ∀ i ∈ P, ∀ x ∈ band i, ∀ j ∈ P,
    common x j = 1-spike i j := by decide +kernel

theorem bandSing {x i} (hx : x ∈ band i) : x ∈ S := (Finset.mem_filter.mp hx).1

variable {r d : Mat} {k : Form}

namespace Frame
variable (h : Frame r d)
include h

theorem one_band {i j} (hi : i ∈ P) (hj : j ∈ P) : ct r i (band j) ≤ 1 := by
  obtain ⟨u,hu⟩ := hueBand j hj
  rw [hu]
  exact h.edge _ hi _

theorem full_band {i j} (hi : i ∈ P) (hj : j ∈ P) (hi4 : ct r i E = 4) :
    ∃ x ∈ band j, r i x = 1 := by
  obtain ⟨u,hu⟩ := hueBand j hj
  have hs := (h.pivot hi).2.2
  have hm : (∑ c, ct r i (hue c)) = ct r i S := (channels _).symm
  have he : (∑ c : C, (1 : ℤ)) = 3 := by decide +kernel
  have ht : 1 ≤ ct r i (hue u) := by
    by_contra! hk
    have H := Finset.sum_lt_sum (s := Finset.univ)
      (fun c _ => h.edge _ hi c) ⟨u,Finset.mem_univ _,hk⟩
    omega
  rw [← hu] at ht
  by_contra! hn
  have h0 : ct r i (band j) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    exact (h.bit i x).resolve_right (hn x hx)
  omega

theorem unique_band {i j x y} (hi : i ∈ P) (hj : j ∈ P)
    (hx : x ∈ band j) (hy : y ∈ band j) (hrx : r i x = 1) (hry : r i y = 1) : x = y := by
  by_contra hn
  have hs : ({x,y} : Finset V) ⊆ band j := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have hl := Finset.sum_le_sum_of_subset_of_nonneg (f := r i) hs (fun _ _ _ => h.nnr _ _)
  rw [Finset.sum_pair hn,hrx,hry] at hl
  exact (show ¬(1+1 : ℤ) ≤ 1 by decide) (hl.trans (h.one_band hi hj))

end Frame

namespace Layout
variable (s : Layout r k) (h : Frame r d)

def tagged (x : V) (c : Pivot) := x ∈ band (s.pv c)

theorem tag {x} (hx : x ∈ S) : ∃ c, s.tagged x c := by
  obtain ⟨i,hi,ht⟩ := hasBand x hx
  obtain ⟨c,hc⟩ := s.piv.surjective ⟨i,hi⟩
  exact ⟨c,by unfold tagged pv; rw [hc]; exact ht⟩

theorem colCommon {x y c e} (hx : s.tagged x c) (hy : s.tagged y e) :
    common x y = spike c e := by
  rw [bandEq _ (s.pm c) _ (s.pm e) _ hx _ hy]
  simp [spike,s.pi.eq_iff]

theorem colMark {x c} (hx : s.tagged x c) (j) : common x (s.pv j) = 1-spike c j := by
  rw [bandHit _ (s.pm c) _ hx _ (s.pm j)]
  simp [spike,s.pi.eq_iff]

include h

theorem witness (i c) (hi : (∑ z, contact k z i) = 4) :
    ∃ x, s.tagged x c ∧ r (s.pv i) x = 1 := by
  refine h.full_band (s.pm i) (s.pm c) ?_
  rw [ct,s.sumE]
  simp_rw [s.inc]
  exact hi

theorem exclusive {i c x y} (hx : s.tagged x c) (hy : s.tagged y c)
    (hrx : r (s.pv i) x = 1) (hry : r (s.pv i) y = 1) : x = y :=
  h.unique_band (s.pm i) (s.pm c) hx hy hrx hry

end Layout
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
