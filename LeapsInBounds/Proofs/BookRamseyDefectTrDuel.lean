module
public import LeapsInBounds.Proofs.BookRamseyDefectTrBag
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Duel

def rowE (n : ℕ) : Finset Slot := Finset.univ.filter fun i => n.testBit i.val
def rowP (n : ℕ) : Finset Pivot := Finset.univ.filter fun i => n.testBit (7+i.val)
def wA (n : ℕ) := stamp n 10
def wB (n : ℕ) := stamp n 11
def slope (n : ℕ) : ℤ := (n >>> 12) % 16

def single (k : Form) (t : Block) (w : Trace) (n : ℕ) :=
  let u := rowE n
  let v := rowP n
  decide (oneBound w u v (wA n) (slope n) < oneScore k t w u v (wA n) (slope n))

def duel (k : Form) (t : Block) (w z : Trace) (j : ℤ) (n : ℕ) :=
  let u := rowE n
  let v := rowP n
  decide (pairBound w z u v (wA n) (wB n) (slope n) <
    pairScore k t w z j u v (wA n) (wB n) (slope n))

def diff (w z : Trace) :=
  w.c != z.c || (List.finRange 7).any (fun i => w.e i != z.e i) ||
    (List.finRange 3).any (fun i => w.p i != z.p i)

def clash (w z : Trace) :=
  w.c == z.c && (List.finRange 3).any (fun i => w.p i == 1 && z.p i == 1)

def reject (k : Form) (t : Block) (w z : Trace) (n : ℕ) :=
  diff w z && (if n.testBit 32 then clash w z else
    duel k t w z 0 n && duel k t w z 1 (n >>> 16))

variable {r d : Mat} {k : Form} {x y : V} {w z : Trace}
variable (s : Layout r k) (h : Frame r d)

theorem wa (n) : 0 ≤ wA n := by unfold wA stamp;split <;> decide
theorem wb (n) : 0 ≤ wB n := by unfold wB stamp;split <;> decide

theorem same (hx : s.reads x w) (hy : s.reads x z) : w = z := by
  have he := s.colCommon hx.1 hy.1
  have hc : ∀ x ∈ S, common x x = 1 := by decide +kernel
  rw [hc _ (bandSing hx.1),spike] at he
  split at he
  · rename_i h'
    exact hx.2.symm.trans ((congrArg (s.view x) h').trans hy.2)
  contradiction

include h

theorem single_ok (hx : s.reads x w) {n} (bad : single k s.block w n = true) : False := by
  exact (s.one_moment h hx (rowE n) (rowP n) (wa n) (slope n)).not_gt (of_decide_eq_true bad)

theorem reject_ok (hx : s.reads x w) (hy : s.reads y z) {n}
    (bad : reject k s.block w z n = true) : False := by
  obtain ⟨hd,hr⟩ := Bool.and_eq_true_iff.mp bad
  have hn : x ≠ y := by
    intro he
    subst y
    rw [same s hx hy] at hd
    simp [diff] at hd
  split at hr
  · simp only [clash,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at hr
    obtain ⟨he,i,_,hw,hz⟩ := hr
    have h₁ : r (s.pv i) x = 1 := by
      rw [h.sym]
      exact (congrArg (fun a : Trace => a.p i) hx.2).trans hw
    have h₂ : r (s.pv i) y = 1 := by
      rw [h.sym]
      exact (congrArg (fun a : Trace => a.p i) hy.2).trans hz
    exact hn (s.exclusive h hx.1 (he.symm ▸ hy.1) h₁ h₂)
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp hr
  rcases h.bit x y with he|he
  · rw [← he] at h0
    exact (s.two_moment h hx hy hn (rowE n) (rowP n) (wa n) (wb n) (slope n)).not_gt (of_decide_eq_true h0)
  · rw [← he] at h1
    exact (s.two_moment h hx hy hn (rowE (n >>> 16)) (rowP (n >>> 16)) (wa _) (wb _) (slope _)).not_gt (of_decide_eq_true h1)

end Duel
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
