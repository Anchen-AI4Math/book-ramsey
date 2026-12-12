module
public import LeapsInBounds.Proofs.BookRamseyDefectTrBare
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


def Tinted (r : Mat) := ∀ z ∈ E, ∀ i ∈ P,
  ct r z (band i) + (∑ j ∈ P, r z j * (1-spike i j)) ≤ 3

theorem band_colour : ∀ i ∈ P, ∃ c : C, band i = hue c ∧
    ∀ j ∈ P, (if (lab j).testBit c.val then (1 : ℤ) else 0) = 1-spike i j :=
  by decide +kernel

theorem noE : ∀ c : C, ∀ x ∈ E, (lab x).testBit c.val = false := by decide +kernel

theorem hiE : ∀ z ∈ E, ∀ c : C, (p.hiCap (lab z) c.val : ℤ) = 3 := by decide +kernel

variable {A : Fin 25 → Fin 25 → ℤ}
    {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
    {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem tinted (hr : RealizedQuot p A a b) :
    Tinted (fun x y => A (b x).1 (b y).1) := by
  intro z hz i hi
  obtain ⟨c,hc,ht⟩ := band_colour i hi
  let f (j : V) := A (b z).1 (b j).1
  have hu : (∑ j, if (lab j).testBit c.val then f j else 0) ≤ (p.hiCap (lab z) c.val : ℤ) :=
    (mixed_count_bounds hr c z).2
  have he : (∑ j ∈ E, if (lab j).testBit c.val then f j else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [noE c x hx]
  have hp : (∑ j ∈ P, if (lab j).testBit c.val then f j else 0) =
      ∑ j ∈ P, f j * (1-spike i j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← ht j hj,mul_ite,mul_one,mul_zero]
  rw [partition,he,hp,hiE z hz c,zero_add,add_comm] at hu
  rw [hc,ct,hue,Finset.sum_filter]
  exact hu

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
