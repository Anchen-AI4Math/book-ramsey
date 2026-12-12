module
public import LeapsInBounds.Proofs.BookRamseyDefectAlignment
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


variable {r d : Mat} {x y z : V}
namespace Frame
variable (h : Frame r d)
include h

theorem counted (hx : x ∈ P) (y : V) :
    dot r x y = ct r y (A0 r x) + ct r y (F r x) := by
  have he (s : Finset V) :
      (∑ i ∈ s, r x i * r y i) = ct r y (s.filter fun z => r x z = 1) := by
    rw [ct, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h.bit x i with a|a <;> simp [a]
  have hp : (∑ i ∈ P, r x i * r y i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hu : r x i ≤ ct r x P := Finset.single_le_sum (fun _ _ => h.nnr _ _) hi
    rw [(h.lowP hx).1] at hu
    rw [le_antisymm hu (h.nnr _ _),zero_mul]
  rw [dot,partition,hp,add_zero,he E,he S]
  rfl

theorem tightRow (hx : x ∈ P) (hz : z ∈ tight r x) :
    ct r z E = 3 ∧ ct r z (A0 r x) = 1 ∧ ct r z (F r x) = 0 ∧
    ∀ i ∈ E, r x i = 0 → r z i = 1 := by
  obtain ⟨hf,hc⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hf
  have hp := h.pair x z (fun h' => Finset.disjoint_left.mp ps hx (h'.symm ▸ hs))
  rw [h.counted hx,hr,hc] at hp
  have ha := h.nn x z
  have h₁ := h.linked hx hf
  have h₂ : 0 ≤ ct r z (F r x) := Finset.sum_nonneg fun _ _ => h.nnr _ _
  have sub : A0 r x ⊆ E := Finset.filter_subset _ _
  let D := E \ A0 r x
  have hn : D.card = 2 := by
    rw [Finset.card_sdiff_of_subset sub,cardA h hx]
    decide +kernel
  have sum : ct r z D + ct r z (A0 r x) = ct r z E := Finset.sum_sdiff sub
  have hi : (∑ _i ∈ D, (1 : ℤ)) = 2 := by rw [Finset.sum_const,hn]; decide
  have le (j) (_hj : j ∈ D) : r z j ≤ 1 := by have := h.bit z j; omega
  have hu : ct r z D ≤ 2 := le_trans (Finset.sum_le_sum le) hi.le
  refine ⟨by omega,by omega,by omega,fun i he he' => ?_⟩
  by_contra hne
  have hb : i ∈ D := Finset.mem_sdiff.mpr ⟨he,fun h' => by
    have := (Finset.mem_filter.mp h').2
    omega⟩
  have hw : ct r z D < 2 := lt_of_lt_of_eq (Finset.sum_lt_sum le
    ⟨i,hb,lt_of_le_of_ne (le i hb) hne⟩) hi
  omega

theorem independent (hx : x ∈ P) (hz : z ∈ F r x) (hy : y ∈ F r x) : r z y = 0 := by
  have ht (i j) (hi : i ∈ F r x) (hj : j ∈ F r x) (hc : common x i = 1) : r i j = 0 := by
    have hn : r i j ≤ ct r i (F r x) := Finset.single_le_sum (fun _ _ => h.nnr _ _) hj
    rw [(h.tightRow hx (Finset.mem_filter.mpr ⟨hi,hc⟩)).2.2.1] at hn
    exact le_antisymm hn (h.nnr _ _)
  by_cases hi : common x z = 1
  · exact ht z y hz hy hi
  by_cases hj : common x y = 1
  · rw [h.sym z y]
    exact ht y z hy hz hj
  obtain ⟨k,hk⟩ := exactKey x hx
  have one := h.cardFilter x (hue k)
  rw [h.hue1 hx k] at one
  unfold card at one
  let W := (hue k).filter fun i => r x i = 1
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show W.card = 1 by exact_mod_cast one)
  have unique (i) (h₀ : i ∈ F r x) (h₁ : common x i ≠ 1) : i = a := by
    obtain ⟨hs,hr⟩ := Finset.mem_filter.mp h₀
    have := share x hx i hs
    have hw : i ∈ W := Finset.mem_filter.mpr ⟨(hk i hs).mp (by omega),hr⟩
    rw [ha] at hw
    exact Finset.mem_singleton.mp hw
  rw [unique z hz hi,unique y hy hj,h.loop]

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles
