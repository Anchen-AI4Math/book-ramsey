module
public import LeapsInBounds.Proofs.BookRamseyDefectPathFull
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator
local instance : NeZero p.n := ⟨by decide⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Dual
variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}
  {t : Choice}

def vertex (i : ℕ) : V := ⟨7 + ((i+2)%15),by change _ < 22;omega⟩

def digit (m n : ℕ) : ℤ := if m.testBit n then 1 else 0
def line (x y z : ℕ) (i : V) : ℤ :=
  let j := fullIdx i
  if j < 6 then digit x j else if j < 12 then digit y (j-6) else digit z (j-12)

def six (x : ℕ) := digit x 0 + digit x 1 + digit x 2 + digit x 3 + digit x 4 + digit x 5
def center (x y z : ℕ) :=
  digit z 1 + digit z 2 + digit x 4 + digit x 5 + digit y 4 + digit y 5
def options (z : ℕ) := (List.range 64).filter fun x => decide (six x + digit z 0 = 3)
def Valid (e : ℤ) (x y z : ℕ) := z ∈ List.range 8 ∧ x ∈ options z ∧
    y ∈ options z ∧ center x y z = 3-e

theorem sums (x y z : ℕ) :
    (∑ i ∈ col l, line x y z i) = six x + digit z 0 ∧
    (∑ i ∈ col r, line x y z i) = six y + digit z 0 ∧
    (∑ i ∈ col c, line x y z i) = center x y z := by
  rw [show col l = ([9,10,11,12,13,14,21] : List V).toFinset by decide +kernel,
      show col r = ([15,16,17,18,19,20,21] : List V).toFinset by decide +kernel,
      show col c = ([7,8,13,14,19,20] : List V).toFinset by decide +kernel]
  repeat rw [List.sum_toFinset _ (by decide +kernel)]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← add_assoc]
  exact ⟨rfl,rfl,rfl⟩

theorem column (hr : Reduced a b t) (w : V) (hw : w ∈ E) :
    ∃ x y z, Valid (μ a b w) x y z ∧ ∀ i ∈ outside, row b i w = line x y z i := by
  let f (i : ℕ) := decide (row b (vertex i) w = 1)
  let x := maskOfCond 6 f
  let y := maskOfCond 6 fun i => f (i+6)
  let z := maskOfCond 3 fun i => f (i+12)
  have he : ∀ i ∈ outside, row b i w = line x y z i := by
    intro i hi
    have id : vertex (fullIdx i) = i :=
      (show ∀ i ∈ outside, vertex (fullIdx i) = i by decide +kernel) i hi
    have bnd : fullIdx i < 15 := Nat.mod_lt _ (by decide)
    have hb : row b i w = 0 ∨ row b i w = 1 := hr.1.hA.binary _ _
    have eq : row b i w = if f (fullIdx i) then 1 else 0 := by
      simp only [f,id,decide_eq_true_eq]
      split <;> omega
    conv_lhs => rw [eq]
    symm
    unfold line
    dsimp only
    split
    · rw [digit,show x.testBit (fullIdx i) = f (fullIdx i) by
        unfold x;rw [testBit_maskOfCond,if_pos (by omega)]]
    split
    · rw [digit,show y.testBit (fullIdx i-6) = f (fullIdx i) by
        unfold y;rw [testBit_maskOfCond,if_pos (by omega)];congr 1;omega]
    · rw [digit,show z.testBit (fullIdx i-12) = f (fullIdx i) by
        unfold z;rw [testBit_maskOfCond,if_pos (by omega)];congr 1;omega]
  have hc (j) : (∑ i ∈ col j, line x y z i) = 3 - (if j = c then μ a b w else 0) := by
    have hw' := (show ∀ w ∈ E, ∀ j, cap w j = 3 by decide +kernel) w hw j
    rw [← hw',← mixed hr.1 w j]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← he i ((show ∀ j, ∀ i ∈ col j, i ∈ outside by decide +kernel) j i hi)]
    exact hr.1.hA.symm _ _
  obtain ⟨h₁,h₂,h₃⟩ := sums x y z
  rw [hc,if_neg (show l ≠ c by decide),sub_zero] at h₁
  rw [hc,if_neg (show r ≠ c by decide),sub_zero] at h₂
  rw [hc,if_pos rfl] at h₃
  exact ⟨x,y,z,⟨List.mem_range.mpr (maskOfCond_lt _ _),
    List.mem_filter.mpr ⟨List.mem_range.mpr (maskOfCond_lt _ _),decide_eq_true h₁.symm⟩,
    List.mem_filter.mpr ⟨List.mem_range.mpr (maskOfCond_lt _ _),decide_eq_true h₂.symm⟩,h₃.symm⟩,he⟩

end Dual
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
