module
public import LeapsInBounds.Proofs.BookRamseyDefectTrioCert
public import LeapsInBounds.Proofs.BookRamseyDefectDuoTransport
public import LeapsInBounds.Proofs.WeightedEdgeCover
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Dual
set_option maxHeartbeats 40000000
set_option maxRecDepth 4096


open WeightedEdgeCover


namespace Trio
open Duo
abbrev d : Design := designs[36]
def xVec : List ℕ := [1,1,1,0,2,0,0,2,0,0,0]
def yVec : List ℕ := [1,2,1,0,1,0,0,2,0,0,0]
def pattern (a b c e f : Fin 2) (j : J d) : ℤ :=
  ([a.val,b.val,c.val,0,e.val,0,0,1+f.val,0,0,0] : List ℕ).getD j.val 0

def second (a b c e f : Fin 2) : ℕ :=
  (if a.val = 1 then 1 else 2) + (if b.val = 1 then 4 else 16) + 8 +
  (if c.val = 1 then 32 else 64) + (if e.val = 1 then 512 else 2048) +
  (if f.val = 1 then 16384 else 65536) + 32768

theorem tab : ∀ a b c e f : Fin 2, a.val + b.val + c.val + e.val + f.val ≤ 3 →
    second a b c e f ∈ options ∧
    (∀ j : J d, bits d (second a b c e f) j = yVec.getD j.val 0 ∧
       bits d (50725 &&& second a b c e f) j = pattern a b c e f j) := by
  decide +kernel

theorem readable (O : J d → ℤ)
    (bd : ∀ j : J d, max 0 ((xVec.getD j.val 0 : ℤ) + yVec.getD j.val 0 -
      room 20 (rootCells d.model) j 8 12) ≤ O j ∧
      O j ≤ min (xVec.getD j.val 0 : ℤ) (yVec.getD j.val 0 : ℤ))
    (sum : (∑ j, O j) ≤ d.model.pairCap (8 : V) (12 : V) 0) :
    ∃ Y ∈ options, ∀ j : J d, bits d Y j = yVec.getD j.val 0 ∧
      bits d (50725 &&& Y) j = O j := by
  let z := fun k : ℕ => O ⟨k%11,by change _ < 11;omega⟩
  have b0 := bd ⟨0,by decide⟩
  change 0 ≤ z 0 ∧ z 0 ≤ 1 at b0
  have b1 := bd ⟨1,by decide⟩
  change 0 ≤ z 1 ∧ z 1 ≤ 1 at b1
  have b2 := bd ⟨2,by decide⟩
  change 0 ≤ z 2 ∧ z 2 ≤ 1 at b2
  have b3 := bd ⟨3,by decide⟩
  change 0 ≤ z 3 ∧ z 3 ≤ 0 at b3
  have b4 := bd ⟨4,by decide⟩
  change 0 ≤ z 4 ∧ z 4 ≤ 1 at b4
  have b5 := bd ⟨5,by decide⟩
  change 0 ≤ z 5 ∧ z 5 ≤ 0 at b5
  have b6 := bd ⟨6,by decide⟩
  change 0 ≤ z 6 ∧ z 6 ≤ 0 at b6
  have b7 := bd ⟨7,by decide⟩
  change 1 ≤ z 7 ∧ z 7 ≤ 2 at b7
  have b8 := bd ⟨8,by decide⟩
  change 0 ≤ z 8 ∧ z 8 ≤ 0 at b8
  have b9 := bd ⟨9,by decide⟩
  change 0 ≤ z 9 ∧ z 9 ≤ 0 at b9
  have b10 := bd ⟨10,by decide⟩
  change 0 ≤ z 10 ∧ z 10 ≤ 0 at b10
  rw [Fin.sum_univ_def] at sum
  change z 0 + (z 1 + (z 2 + (z 3 + (z 4 + (z 5 + (z 6 + (z 7 + (z 8 + (z 9 + (z 10 + (0))))))))))) ≤ 4 at sum
  let v0 : Fin 2 := ⟨(z 0 - 0).toNat,by omega⟩
  have h0 : (v0.val : ℤ) = z 0 - 0 := by unfold v0;simp only;omega
  let v1 : Fin 2 := ⟨(z 1 - 0).toNat,by omega⟩
  have h1 : (v1.val : ℤ) = z 1 - 0 := by unfold v1;simp only;omega
  let v2 : Fin 2 := ⟨(z 2 - 0).toNat,by omega⟩
  have h2 : (v2.val : ℤ) = z 2 - 0 := by unfold v2;simp only;omega
  let v3 : Fin 2 := ⟨(z 4 - 0).toNat,by omega⟩
  have h3 : (v3.val : ℤ) = z 4 - 0 := by unfold v3;simp only;omega
  let v4 : Fin 2 := ⟨(z 7 - 1).toNat,by omega⟩
  have h4 : (v4.val : ℤ) = z 7 - 1 := by unfold v4;simp only;omega
  obtain ⟨hy,hv⟩ := tab v0 v1 v2 v3 v4 (by omega)
  refine ⟨_,hy,fun j => ⟨(hv j).1,(hv j).2.trans ?_⟩⟩
  have lt : j.val < 11 := j.isLt
  have hj : O j = z j.val := by simp [z,Nat.mod_eq_of_lt lt]
  rw [hj]
  unfold pattern
  generalize he : j.val = i at *
  interval_cases i <;> norm_num [List.getD] <;> omega
end Trio

end Five.Dual
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
