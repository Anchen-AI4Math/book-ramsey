module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTrace
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


def pop7 (m : ℕ) : ℕ := (38688605477795291639177638255174619524745213742638081737860757693208305674782301095493395244431646846014899907793992 >>> (3*(m%128))) % 8
def pop3 (m : ℕ) : ℕ := (6886472 >>> (3*(m%8))) % 8

theorem pop7eq (m : ℕ) : (pop7 m : ℤ) = ∑ z : Slot, stamp m z.val := by
  have h : ∀ w : Fin 128, (pop7 w.val : ℤ) = ∑ z : Slot, stamp w.val z.val :=
    by decide +kernel
  have H := h ⟨m%128, Nat.mod_lt _ (by decide)⟩
  dsimp only [pop7] at H ⊢
  rw [Nat.mod_mod] at H
  refine H.trans (Finset.sum_congr rfl fun z _ => ?_)
  change stamp (m % 2^7) _ = _
  unfold stamp
  rw [Nat.testBit_mod_two_pow]
  simp [z.isLt]

theorem pop3eq (m : ℕ) : (pop3 m : ℤ) = ∑ i : Pivot, stamp m i.val := by
  have h : ∀ w : Fin 8, (pop3 w.val : ℤ) = ∑ i : Pivot, stamp w.val i.val :=
    by decide +kernel
  have H := h ⟨m%8, Nat.mod_lt _ (by decide)⟩
  dsimp only [pop3] at H ⊢
  rw [Nat.mod_mod] at H
  refine H.trans (Finset.sum_congr rfl fun z _ => ?_)
  change stamp (m % 2^3) _ = _
  unfold stamp
  rw [Nat.testBit_mod_two_pow]
  simp [z.isLt]

def rowMask (k : Form) (i : Pivot) :=
  maskOfCond 7 (fun z => if hz : z < 7 then (shape k ⟨z,hz⟩).val.testBit i.val else false)

theorem rowMask_spec : ∀ k i z, stamp (rowMask k i) z.val = contact k z i :=
  by decide +kernel

theorem popErow (k i m) :
    (pop7 (m &&& rowMask k i) : ℤ) = ∑ z : Slot, stamp m z.val * contact k z i := by
  rw [pop7eq]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← rowMask_spec]
  unfold stamp
  rw [Nat.testBit_and]
  cases m.testBit z.val <;> cases (rowMask k i).testBit z.val <;> decide

theorem popPmask (m c) : (pop3 (m >>> 7) : ℤ) = ∑ i, (decode m c).p i := by
  simp [pop3eq,decode,stamp,Nat.testBit_shiftRight,add_comm]

def profileCap (k : Form) (c : Pivot) (m : ℕ) (i : Pivot) :=
  decide (pop7 (m &&& rowMask k i) + (if m.testBit (7+i.val) then 2 else 0) +
    (if c = i then 0 else 1) ≤ 4)

def eligible (k : Form) (i c : Pivot) (m : ℕ) : Bool :=
  m.testBit (7+i.val) && decide (2+pop3 (m >>> 7) ≤ pop7 m) &&
    profileCap k c m 0 && profileCap k c m 1 && profileCap k c m 2

def bag (k : Form) (i c : Pivot) : List ℕ := (List.range 1024).filter (eligible k i c)

variable {r d : Mat} {k : Form}
namespace Layout
variable (s : Layout r k) (h : Frame r d)
include h

theorem pick {i} (c : Pivot) (hi : (∑ z, contact k z i) = 4) :
    ∃ m ∈ bag k i c, ∃ x, s.reads x (decode m c) := by
  obtain ⟨x,hx,hp⟩ := s.witness h i c hi
  obtain ⟨m,hm,hh⟩ := s.encoded h hx
  have hs := s.enough h hh
  rw [← popPmask] at hs
  have he : 2 + pop3 (m >>> 7) ≤ pop7 m := by
    have hz : (pop7 m : ℤ) = ∑ z, (decode m c).e z := pop7eq m
    omega
  have ht : m.testBit (7+i.val) = true := by
    have H := congrArg (fun v : Trace => v.p i) hh.2
    simp only [view,h.sym x (s.pv i),hp,decode,stamp] at H
    split at H <;> first | assumption | contradiction
  have hv (j) : profileCap k c m j = true := by
    have H := s.pivotCap h hh j
    have hj : (pop7 (m &&& rowMask k j) : ℤ) = ∑ z, (decode m c).e z * contact k z j := popErow _ _ _
    rw [← hj] at H
    simp only [profileCap,decide_eq_true_eq]
    change _ + 2 * stamp m (7+j.val) + (1-spike c j) ≤ 4 at H
    unfold stamp spike at H
    split_ifs at H ⊢ <;> omega
  exact ⟨m,List.mem_filter.mpr ⟨List.mem_range.mpr hm,by simp [eligible,ht,he,hv]⟩,x,hh⟩

end Layout
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
