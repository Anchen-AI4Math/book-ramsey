module
public import LeapsInBounds.Proofs.BookRamseyDefectTrLimits
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


abbrev POrder := Pivot ≃ {z // z ∈ P}
abbrev EOrder := Slot ≃ {z // z ∈ E}

def mark (r : Mat) (b : POrder) (x : V) : Stamp :=
  ⟨maskOfCond 3 (fun k => if hk : k < 3 then decide (r (b ⟨k,hk⟩).1 x = 1) else false),
    maskOfCond_lt _ _⟩

def freq (r : Mat) (b : POrder) (m : Stamp) : ℤ :=
  (E.filter fun x => mark r b x = m).card

structure Layout (r : Mat) (k : Form) where
  piv : POrder
  e : EOrder
  hits : ∀ i j, r (piv i).1 (e j).1 = edgeBit (shape k j) i

variable {r d : Mat} (b : POrder)

theorem aggregate (f : Stamp → ℤ) :
    (∑ m, freq r b m * f m) = ∑ x ∈ E, f (mark r b x) := by
  simp only [freq,Finset.card_filter,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

namespace Frame
variable (h : Frame r d)
include h

theorem read (x i) : edgeBit (mark r b x) i = r (b i).1 x := by
  have hm : (mark r b x).val.testBit i.val = decide (r (b i).1 x = 1) := by
    unfold mark
    rw [testBit_maskOfCond,if_pos i.isLt,dif_pos i.isLt]
  simp only [edgeBit,hm,decide_eq_true_eq]
  split <;> have := h.bit (b i).1 x <;> omega

theorem limits : Limits (freq r b) := by
  refine ⟨fun _ => Int.natCast_nonneg _,?_,?_,?_⟩
  · have hw := aggregate (r := r) b (fun _ => 1)
    simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at hw
    exact hw.trans cardE
  · intro i
    rw [size,aggregate]
    simp_rw [h.read b]
    exact (h.pivot (b i).2).2.1
  · intro i j hn
    rw [cross,aggregate]
    simp_rw [h.read b]
    have hp := h.pair (b i).1 (b j).1 (fun he => hn (b.injective (Subtype.ext he)))
    rw [pivotMeet _ (b i).2 _ (b j).2 (fun he => hn (b.injective (Subtype.ext he)))] at hp
    refine le_trans (b := dot r (b i).1 (b j).1)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => mul_nonneg (h.nnr _ _) (h.nnr _ _))) ?_
    have := h.nn (b i).1 (b j).1
    have := h.nnr (b i).1 (b j).1
    omega

theorem layout : ∃ k, Nonempty (Layout r k) := by
  let a : POrder := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe]; decide +kernel)
  obtain ⟨k,u,he⟩ := (h.limits a).classified
  have hc (m) : (Finset.univ.filter fun i => reorder u (shape k i) = m).card =
      (E.filter fun z => mark r a z = m).card := by
    have hw := (congrFun he m).symm
    unfold target freq at hw
    exact_mod_cast hw
  obtain ⟨g,hg⟩ := LeapsInBounds.Proofs.LabelFiberTransport.exists_equiv_of_finset_fiber_counts
    Finset.univ E (fun i => reorder u (shape k i)) (mark r a) hc
  let v : Slot ≃ {i : Slot // i ∈ Finset.univ} :=
    ⟨fun i => ⟨i, Finset.mem_univ _⟩,fun i => i.1, fun _ => rfl, fun _ => rfl⟩
  have hi : Function.Injective (rotate u) := fun i j => rotate_perm u i j
  let rot := Equiv.ofBijective (rotate u) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  refine ⟨k,⟨⟨rot.symm.trans a,v.trans g,?_⟩⟩⟩
  intro i j
  change r (a (rot.symm i)).1 (g (v j)).1 = _
  rw [← h.read a,hg (v j),reorder_read]
  exact congrArg (edgeBit (shape k j)) (rot.apply_symm_apply i)

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
