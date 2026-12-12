module
public import LeapsInBounds.Proofs.BookRamseyDefectShapeModel
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


open LeapsInBounds.Proofs.IncidenceCuts

namespace Model
variable {k : Kind} {t : Block} (h : Model k t)

def idx (x y : Cell) := 15 * (min x y).val + (max x y).val

def flags (t : Block) (n : ℕ) : Bool :=
  if h : n/15 < 15 then decide (t ⟨n/15,h⟩ ⟨n%15,Nat.mod_lt n (by decide)⟩ = 1) else false

def red (a : ℕ) (x y : Cell) : ℤ :=
  if a.testBit (idx x y) then 1 else 0

def possible (b : ℕ) (x y : Cell) : ℤ :=
  if b.testBit (idx x y) || x == y then 0 else 1

def chargeAt (a b : ℕ) (x y : Cell) (c : ℤ) :=
  if c < 0 then possible b x y * c else red a x y * c

def weight (k : Kind) (W : Finset I) (q : ℤ) (y : Cell) :=
  (∑ i ∈ W, inc k y i) - q

def floorCharge (k : Kind) (a b : ℕ) (x : Cell) (W : Finset I) (q : ℤ) :=
  (∑ y, chargeAt a b x y (weight k W q y)) + q * valency k x

def lowerPair (k : Kind) (a : ℕ) (x y : Cell) :=
  2*red a x y + (∑ z, red a x z * red a y z) + ∑ i, inc k x i * inc k y i

include h

theorem flag (x y) : flags t (idx x y) = true ↔ t x y = 1 := by
  have h₁ : idx x y / 15 = (min x y).val := by
    unfold idx
    have := (max x y).isLt
    omega
  have h₂ : idx x y % 15 = (max x y).val := by
    unfold idx
    have := (max x y).isLt
    omega
  rw [flags,dif_pos (by omega),decide_eq_true_eq]
  have he : (⟨idx x y / 15,by omega⟩ : Cell) = min x y := Fin.ext h₁
  have he' : (⟨idx x y % 15,by omega⟩ : Cell) = max x y := Fin.ext h₂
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

/-- Add several empty-cell capacities and subtract q copies of the
row degree. Use signed coefficient bounds on undecided positions. -/
theorem columnCut {a b} (x : Cell) (W : Finset I) (q : ℤ)
    (bad : (∑ i ∈ W, limit k x i) < floorCharge k a b x W q) :
    Cut (flags t) a b := by
  intro hs
  have hu := Finset.sum_le_sum (s := W) (fun i _ => h.col x i)
  rw [Finset.sum_comm] at hu
  have hl : (∑ y, chargeAt a b x y (weight k W q y)) ≤
      ∑ y, t x y * weight k W q y := by
    refine Finset.sum_le_sum fun y _ => ?_
    unfold chargeAt
    split
    · rename_i hn
      exact mul_le_mul_of_nonpos_right (h.bounds hs x y).2 hn.le
    · rename_i hn
      exact mul_le_mul_of_nonneg_right (h.bounds hs x y).1 (not_lt.mp hn)
  have he : (∑ y, t x y * weight k W q y) =
      (∑ y, ∑ i ∈ W, t x y * inc k y i) - q * valency k x := by
    simp_rw [weight,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul,h.row]
    rw [mul_comm (valency k x)]
  rw [he] at hl
  unfold floorCharge at bad
  omega

theorem pairCut {a} (x y : Cell) (bad : x ≠ y ∧ 4 < lowerPair k a x y) :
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
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor
