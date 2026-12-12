module
public import LeapsInBounds.Proofs.BookRamseyDefectTripleSupports
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


abbrev J := Fin 14
def pattern : J → Mask := ![11,22,44,25,50,37,19,38,13,26,52,41,21,42]

def noPath (m : Mask) : Prop :=
  ∀ i : I, ¬ (bit m i = 1 ∧ bit m (i+1) = 1 ∧ bit m (i+1+1) = 1)

theorem patterns :
    ∀ m : Mask, bitCountN 6 m.val = 3 →
      (∀ i : I, ¬ (bit m i = 1 ∧ bit m (i+1) = 1 ∧ bit m (i+1+1) = 1)) →
      ∃ j, pattern j = m := by decide +kernel

theorem pinj : Function.Injective pattern :=
  fun i j => (show ∀ i j, pattern i = pattern j → i = j by decide +kernel) i j

abbrev Profile := J → ℤ
def lineCt (n : Profile) (i : I) := ∑ j, n j * bit (pattern j) i
def pairCt (n : Profile) (i k : I) := ∑ j, n j * (bit (pattern j) i * bit (pattern j) k)

structure Counts (n : Profile) : Prop where
  nn : ∀ j, 0 ≤ n j
  line : ∀ i, lineCt n i = 3
  pair : ∀ i j, i ≠ j → pairCt n i j ≤ target i j

variable {r : Mat}
namespace Ring6
variable (s : Ring6 r) (h : Frame r)

def freq (j : J) : ℤ := ((H r).filter fun z => pattern j = s.mask z).card

include h

theorem ok {x} (hx : x ∈ S) : noPath (s.mask x) := by
  rintro i ⟨ha,hb,hc⟩
  rw [s.read h] at ha hb hc
  have hn : i ≠ i+1+1 := (show ∀ i : I, i ≠ i+1+1 by decide +kernel) i
  exact h.noThree (s.mem i) (s.mem (i+1)) (s.mem (i+1+1)) hx (s.next i)
    (s.next (i+1)) (s.inj.ne hn) ((h.sym _ _).trans ha) ((h.sym _ _).trans hb) ((h.sym _ _).trans hc)

theorem shape {x} (hx : x ∈ H r) : ∃ j, pattern j = s.mask x := by
  obtain ⟨hs,he⟩ := Finset.mem_filter.mp hx
  have := s.size h x
  exact patterns _ (by omega) (s.ok h hs)

theorem via (u : Mask → ℤ) : (∑ z ∈ H r, u (s.mask z)) = ∑ j, s.freq j * u (pattern j) := by
  have hw (j : J) : s.freq j * u (pattern j) =
      ∑ z ∈ H r, if pattern j = s.mask z then u (s.mask z) else 0 := by
    rw [← Finset.sum_filter]
    have hc : s.freq j * u (pattern j) =
        ∑ _z ∈ (H r).filter (fun z => pattern j = s.mask z), u (pattern j) := by
      rw [Finset.sum_const,nsmul_eq_mul]; rfl
    rw [hc]
    exact Finset.sum_congr rfl fun _ hz => congrArg u (Finset.mem_filter.mp hz).2
  simp_rw [hw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨j,hj⟩ := s.shape h hz
  rw [Finset.sum_eq_single j]
  · exact (if_pos hj).symm
  · intro i _ hi
    exact if_neg (fun he => hi (pinj (he.trans hj.symm)))
  · simp

theorem counts : Counts s.freq := by
  refine ⟨fun _ => Int.natCast_nonneg _,?_,?_⟩
  · intro i
    exact (s.via h (fun m => bit m i)).symm.trans (s.line h i)
  · intro i j hn
    rw [← s.dot h i j hn]
    exact le_trans (s.via h (fun m => bit m i * bit m j)).symm.le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
        (fun _ _ _ => mul_nonneg (by unfold bit;split <;> omega) (by unfold bit;split <;> omega)))

end Ring6
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor
