module
public import LeapsInBounds.Proofs.BookRamseyDefectForced
public import LeapsInBounds.Proofs.WeightedEdgeCover
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Dual
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096


open WeightedEdgeCover


abbrev V := Fin 20
abbrev I := Fin 18

/-- The permutation puts the two selected vertices in the final two positions. -/
structure Layout where
  d : Design
  perm : Equiv.Perm V

variable (r : Layout)
def pivot := r.perm 18
def partner := r.perm 19
def toHigh (i : ℕ) := r.perm ⟨i%20, Nat.mod_lt _ (by decide)⟩
def ext (i : I) := toHigh r i.val
def mask (i : ℕ) := r.d.M.getD (toHigh r i).val 0
def tx (X i : ℕ) := X.testBit (toHigh r i).val
def bx (Y i : ℕ) := Y.testBit (toHigh r i).val
def valZ (b : Bool) : ℤ := if b then 1 else 0
def full (X Y i : ℕ) := mask r i + (if tx r X i then 32 else 0) + (if bx r Y i then 64 else 0)

def cap (X Y i a : ℕ) : ℤ :=
  let l := r.d.M.getD (pivot r).val 0
  let m := r.d.M.getD (partner r).val 0
  if a < 5 then
    (r.d.model.hiCap (mask r i) a : ℤ) - valZ (tx r X i) * valZ (l.testBit a) -
      valZ (bx r Y i) * valZ (m.testBit a)
  else if a = 5 then 4 - 2 * valZ (tx r X i) - bitCountN 5 (mask r i &&& l) -
    valZ (bx r Y i) * valZ (X.testBit (partner r).val)
  else 4 - 2 * valZ (bx r Y i) - bitCountN 5 (mask r i &&& m) -
    valZ (tx r X i) * valZ (Y.testBit (pivot r).val)

def cfg (X Y : ℕ) : CapConfig 18 7 where
  M := full r X Y
  minExtDeg := 0
  allowedDeg _ d := decide (d = 9)
  U i _ a := cap r X Y i a
  K i j _ _ e := 4 - 2 * valZ e - bitCountN 5 (mask r i &&& mask r j) -
    valZ (tx r X i) * valZ (tx r X j) - valZ (bx r Y i) * valZ (bx r Y j)

def fields (X Y : ℕ) : Prop := ∀ i : I,
    bitCount 7 (full r X Y i.val) ≤ 9 ∧
    (bitCount 7 (full r X Y i.val) : ℤ) =
      (bitCountN 5 (mask r i.val) : ℤ) + valZ (tx r X i.val) + valZ (bx r Y i.val) ∧
    (∀ j : Fin 5, (full r X Y i.val).testBit j.val = (mask r i.val).testBit j.val) ∧
    (full r X Y i.val).testBit 5 = tx r X i.val ∧ (full r X Y i.val).testBit 6 = bx r Y i.val

instance (X Y : ℕ) : Decidable (fields r X Y) := by unfold fields; infer_instance

def init : WeightedEdgeCover.State 18 where
  A := (List.range 18).map fun i => clearBit 262143 i
  F := List.replicate 18 0
  D := List.replicate 18 512


def tested (X Y : ℕ) (t : CertTree) := checkCert (cfg r X Y) 9 init t
theorem init_valid (X Y : ℕ) {adj : I → I → Bool} (h : Realized (cfg r X Y) (fun _ => 9) adj) :
    StateValid (cfg r X Y) init (fun _ => 9) adj := by
  have f : ∀ i : I, (init.D.getD i.val 0).testBit 9 = true ∧
      (∀ j : I, (init.F.getD i.val 0).testBit j.val = false ∧
        (init.A.getD i.val 0).testBit j.val = decide (i ≠ j)) := by decide +kernel
  refine ⟨rfl,rfl,rfl,fun i => (f i).1,?_,?_⟩
  · intro i j hij
    rw [((f i).2 j).2,decide_eq_true_eq]
    rintro rfl
    rw [h.loopless] at hij
    contradiction
  · intro i j hij
    rw [((f i).2 j).1] at hij
    contradiction

theorem ext_spec :
    (∀ i : I, ext r i ≠ pivot r ∧ ext r i ≠ partner r) ∧
    (∀ i j : I, ext r i = ext r j → i = j) := by
  have hh (i : I) : ext r i = r.perm (Fin.castSucc i).castSucc := by
    unfold ext toHigh
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  simp only [hh,pivot,partner,ne_eq,Equiv.apply_eq_iff_eq]
  decide +kernel

theorem split20 (f : V → ℤ) :
    (∑ z, f z) = (∑ j : I, f (ext r j)) + f (pivot r) + f (partner r) := by
  rw [← Equiv.sum_comp r.perm f,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  have hh (i : I) : ext r i = r.perm (Fin.castSucc i).castSucc := by
    unfold ext toHigh
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  simp only [hh]
  rfl

end Five.Dual
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
