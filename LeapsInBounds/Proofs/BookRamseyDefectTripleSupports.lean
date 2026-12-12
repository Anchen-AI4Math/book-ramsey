module
public import LeapsInBounds.Proofs.BookRamseyDefectCycle6
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


variable {r : Mat}
abbrev Mask := Fin 64
def bit (m : Mask) (i : I) : ℤ := if m.val.testBit i.val then 1 else 0
def target (i j : I) : ℤ := 3 - 2*link i j - ∑ k : I, link i k * link j k

namespace Ring6
variable (s : Ring6 r) (h : Frame r)

def atE (i : I) := (s.e i).1
def mask (x : V) : Mask :=
  ⟨maskOfCond 6 (fun k => if hk : k < 6 then decide (r x (s.atE ⟨k,hk⟩) = 1) else false),
    maskOfCond_lt _ _⟩

theorem mem (i) : s.atE i ∈ E := (s.e i).2

theorem inj : Function.Injective s.atE :=
  fun _ _ he => s.e.injective (Subtype.ext he)

theorem sum (u : V → ℤ) : (∑ z ∈ E, u z) = ∑ i : I, u (s.atE i) := by
  unfold atE
  rw [s.e.sum_comp (fun z => u z.1), ← Finset.sum_attach]
  rfl

include h

theorem matchLink (i j) : r (s.atE i) (s.atE j) = link i j := by
  have prev : r (s.atE i) (s.atE (i-1)) = 1 := (h.sym (s.atE i) (s.atE (i-1))).trans (by
    have hn := s.next (i-1)
    rw [sub_add_cancel] at hn
    exact hn)
  unfold link
  split
  · rename_i hj
    rcases hj with hj|hi
    · subst j
      exact s.next i
    · subst i
      rw [h.sym]
      exact s.next j
  rename_i hn
  have ha : i+1 ≠ i-1 := (show ∀ i : I, i+1 ≠ i-1 by decide +kernel) i
  exact h.saturated (s.mem i) (s.mem (i+1)) (s.mem (i-1)) (s.inj.ne ha)
    (s.next i) prev (s.mem j) (s.inj.ne (fun he => hn (Or.inl he)))
    (s.inj.ne (fun he => hn (Or.inr (by rw [he,sub_add_cancel]))))

theorem read (x i) : bit (s.mask x) i = r x (s.atE i) := by
  have hm : (s.mask x).val.testBit i.val = decide (r x (s.atE i) = 1) := by
    unfold mask
    rw [testBit_maskOfCond,if_pos i.isLt,dif_pos i.isLt]
  simp only [bit,hm,decide_eq_true_eq]
  split <;> have := h.bit x (s.atE i) <;> omega

theorem size (x) : (bitCountN 6 (s.mask x).val : ℤ) = ct r x E := by
  rw [ct,s.sum,bitCountN_eq_sum,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← s.read h]
  simp [bit]

theorem dot (i j) (hn : i ≠ j) :
    (∑ z ∈ S, bit (s.mask z) i * bit (s.mask z) j) = target i j := by
  have H := h.tight (s.mem i) (s.mem j) (s.inj.ne hn)
  rw [charge,s.matchLink h,jointOn,s.sum] at H
  simp_rw [s.matchLink h] at H
  have he : (∑ z ∈ S, bit (s.mask z) i * bit (s.mask z) j) =
      jointOn r (s.atE i) (s.atE j) S := by
    exact Finset.sum_congr rfl fun z _ => by rw [s.read h,s.read h,h.sym z,h.sym z]
  rw [he,target]
  omega

theorem line (i) : (∑ z ∈ H r, bit (s.mask z) i) = 3 := by
  rw [← h.hot (s.mem i)]
  exact Finset.sum_congr rfl fun z _ => (s.read h z i).trans (h.sym _ _)

end Ring6
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor
