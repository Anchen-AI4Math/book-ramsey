module
public import LeapsInBounds.Proofs.BookRamseyDefectTriad
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


abbrev Pivot := Fin 3
abbrev Slot := Fin 7
abbrev Stamp := Fin 8
abbrev Form := Fin 27
abbrev Move := Fin 6
abbrev Levels := Stamp → ℤ

def edgeBit (m : Stamp) (i : Pivot) : ℤ := if m.val.testBit i.val then 1 else 0

def shape : Form → Slot → Stamp :=
  ![![0,0,3,5,6,7,7],
    ![0,1,2,4,7,7,7],
    ![0,1,2,5,6,7,7],
    ![0,1,3,5,6,6,7],
    ![0,1,3,5,6,7,7],
    ![0,3,3,5,5,6,6],
    ![0,3,3,5,5,6,7],
    ![1,1,2,4,6,7,7],
    ![1,1,2,4,7,7,7],
    ![1,1,2,5,6,6,7],
    ![1,1,2,5,6,7,7],
    ![1,1,3,5,6,6,6],
    ![1,1,3,5,6,6,7],
    ![1,1,3,5,6,7,7],
    ![1,2,3,4,5,6,7],
    ![1,2,3,4,5,7,7],
    ![1,2,3,5,5,6,6],
    ![1,2,3,5,5,6,7],
    ![1,2,3,5,6,7,7],
    ![1,2,5,5,6,6,7],
    ![1,3,3,5,5,6,6],
    ![1,3,3,5,5,6,7],
    ![1,3,3,5,6,6,6],
    ![1,3,3,5,6,6,7],
    ![3,3,3,5,5,5,6],
    ![3,3,3,5,5,6,6],
    ![3,3,5,5,6,6,7]]

def rotate : Move → Pivot → Pivot :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]

def reorder (d : Move) (m : Stamp) : Stamp :=
  ⟨maskOfCond 3 (fun k => if hk : k < 3 then m.val.testBit (rotate d ⟨k,hk⟩).val else false),
    maskOfCond_lt _ _⟩

theorem rotate_perm : ∀ d i j, rotate d i = rotate d j → i = j := by decide +kernel

theorem reorder_read : ∀ d m i, edgeBit (reorder d m) i = edgeBit m (rotate d i) := by
  decide +kernel

def target (k : Form) (d : Move) (m : Stamp) : ℤ :=
  (Finset.univ.filter fun i => reorder d (shape k i) = m).card

def code (a b c u v w : Fin 3) (z : Fin 4) : Levels :=
  let a' := (a.val : ℤ)+4
  let b' := (b.val : ℤ)+4
  let c' := (c.val : ℤ)+4
  let u' := (u.val : ℤ)+1
  let v' := (v.val : ℤ)+1
  let w' := (w.val : ℤ)+1
  let t := (z.val : ℤ)
  ![7+u'+v'+w'-a'-b'-c'-t,a'-u'-v'+t,b'-u'-w'+t,u'-t,c'-v'-w'+t,v'-t,w'-t,t]

set_option maxHeartbeats 5000000 in
theorem code_cover : ∀ a b c u v w z,
    (∀ i, 0 ≤ code a b c u v w z i) →
    ∃ k d, ∀ m, code a b c u v w z m = target k d m := by
  decide +kernel

def size (n : Levels) (i : Pivot) := ∑ m, n m * edgeBit m i
def cross (n : Levels) (i j : Pivot) := ∑ m, n m * (edgeBit m i * edgeBit m j)

structure Limits (n : Levels) : Prop where
  nn : ∀ m, 0 ≤ n m
  total : (∑ m, n m) = 7
  four : ∀ i, 4 ≤ size n i
  share : ∀ i j, i ≠ j → cross n i j ≤ 3

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
