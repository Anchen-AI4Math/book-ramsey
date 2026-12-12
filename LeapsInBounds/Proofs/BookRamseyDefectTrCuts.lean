module
public import LeapsInBounds.Proofs.BookRamseyDefectTrModel
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


open LeapsInBounds.Proofs.IncidenceCuts

def floorMoment (q a b : ℤ) :=
  if q < a then residual q a else if b < q then residual q b else 0

theorem floorMoment_le {q a b x : ℤ} (ha : a ≤ x) (hb : x ≤ b) :
    floorMoment q a b ≤ residual q x := by
  unfold floorMoment
  split
  · rename_i hq
    have := mul_nonneg (show 0 ≤ x-a by omega) (show 0 ≤ x+a-2*q-1 by omega)
    unfold residual
    nlinarith
  split
  · rename_i hq
    have := mul_nonneg (show 0 ≤ b-x by omega) (show 0 ≤ 2*q+1-b-x by omega)
    unfold residual
    nlinarith
  exact residual_nn _ _

namespace Model
variable {k : Form} {t : Block} (h : Model k t)

def idx (x y : Slot) := 7 * (min x y).val + (max x y).val

def flags (t : Block) (n : ℕ) : Bool :=
  if h : n/7 < 7 then decide (t ⟨n/7,h⟩ ⟨n%7,Nat.mod_lt n (by decide)⟩ = 1) else false

def red (a : ℕ) (x y : Slot) : ℤ :=
  if a.testBit (idx x y) then 1 else 0

def possible (b : ℕ) (x y : Slot) : ℤ :=
  if b.testBit (idx x y) || x == y then 0 else 1


def lowerPair (k : Form) (a : ℕ) (x y : Slot) :=
  2*red a x y + (∑ z, red a x z * red a y z) + ∑ i, contact k x i * contact k y i

def lowerMoment (k : Form) (a b : ℕ) (u : Finset Slot) (v : Finset Pivot) (q : ℤ) :=
  (∑ x, floorMoment q (valECol k (red a) u v x) (valECol k (possible b) u v x)) +
    ∑ i, residual q (valPCol k u v i)

include h

theorem flag (x y) : flags t (idx x y) = true ↔ t x y = 1 := by
  have h₁ : idx x y / 7 = (min x y).val := by
    unfold idx
    have := (max x y).isLt
    omega
  have h₂ : idx x y % 7 = (max x y).val := by
    unfold idx
    have := (max x y).isLt
    omega
  rw [flags,dif_pos (by omega),decide_eq_true_eq]
  have he : (⟨idx x y / 7,by omega⟩ : Slot) = min x y := Fin.ext h₁
  have he' : (⟨idx x y % 7,by omega⟩ : Slot) = max x y := Fin.ext h₂
  rw [he,he']
  rcases le_total x y with hz|hz
  · rw [min_eq_left hz,max_eq_right hz]
  · rw [min_eq_right hz,max_eq_left hz,h.sym]

theorem bounds {a b} (hs : Fits (flags t) a b) (x y) :
    red a x y ≤ t x y ∧ t x y ≤ possible b x y := by
  have hb := h.bit x y
  constructor
  · unfold red
    split
    · rename_i ha
      exact ((h.flag x y).mp (hs.1 _ ha)).ge
    · omega
  · unfold possible
    split
    · rename_i hw
      rcases Bool.or_eq_true_iff.mp hw with hx|he
      · have hn : t x y ≠ 1 := fun he => by
          have h' := (h.flag x y).mpr he
          rw [hs.2 _ hx] at h'
          contradiction
        omega
      · rw [eq_of_beq he,h.loop]
    · omega


theorem rowCut {b} (x : Slot) (bad : (∑ y, possible b x y) < ∑ i, contact k x i) :
    Cut (flags t) 0 b := by
  intro hs
  exact bad.not_ge ((h.row x).trans (Finset.sum_le_sum fun y _ => (h.bounds hs x y).2))

theorem colCut {a} (x : Slot) (i : Pivot)
    (bad : 4 < (∑ y, red a x y * contact k y i) + 2*contact k x i) :
    Cut (flags t) a 0 := by
  intro hs
  refine bad.not_ge (le_trans (add_le_add_left ?_ _) (h.col x i))
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
    (h.bounds hs x y).1 (by unfold contact edgeBit;split <;> omega)

theorem momentCut {a b} (u : Finset Slot) (v : Finset Pivot) (q : ℤ)
    (bad : momentCap (u.card + (v.card : ℤ)) v.card q < lowerMoment k a b u v q) :
    Cut (flags t) a b := by
  intro hs
  refine bad.not_ge (le_trans (add_le_add_left ?_ _) (h.moment u v q))
  refine Finset.sum_le_sum fun x _ => floorMoment_le ?_ ?_
  · exact add_le_add_left (Finset.sum_le_sum fun y _ =>
      add_le_add_left (h.bounds hs y x).1 _) _
  · exact add_le_add_left (Finset.sum_le_sum fun y _ =>
      add_le_add_left (h.bounds hs y x).2 _) _

theorem pairCut {a} (x y : Slot) (bad : x ≠ y ∧ 4 < lowerPair k a x y) :
    Cut (flags t) a 0 := by
  intro hs
  have hu := h.pair x y bad.1
  have h₁ := (h.bounds hs x y).1
  have hl : (∑ z, red a x z * red a y z) ≤ ∑ z, t x z * t y z :=
    Finset.sum_le_sum fun z _ => mul_le_mul (h.bounds hs x z).1 (h.bounds hs y z).1
      (by unfold red;split <;> omega) (by have := h.bit x z;omega)
  have H := bad.2
  unfold lowerPair at H
  omega

end Model
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
