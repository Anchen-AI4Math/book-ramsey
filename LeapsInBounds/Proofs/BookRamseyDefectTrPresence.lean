module
public import LeapsInBounds.Proofs.BookRamseyDefectTrDuel
public import LeapsInBounds.Proofs.BookRamseyDefectTrQuorum
public import LeapsInBounds.Proofs.BookRamseyDefectTrBare
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort
open LeapsInBounds.Proofs.IncidenceCuts
open Duel
variable {r d : Mat} {k : Form}

def key (m : ℕ) (c : Pivot) := 3*m+c.val
def read (n : ℕ) := decode (n/3) ⟨n%3, Nat.mod_lt _ (by decide)⟩
theorem unpack (m c) : read (key m c) = decode m c := by
  have : (⟨key m c % 3, Nat.mod_lt _ (by decide)⟩ : Pivot) = c :=
    Fin.ext (by dsimp only [key]; omega)
  rw [read,this,show key m c / 3 = m by unfold key; omega]

variable (s : Layout r k) (h : Frame r d)

noncomputable def present (n : ℕ) : Bool := by
  classical
  exact decide (∃ x, s.reads x (read n))

theorem seen (n) : present s n = true ↔ ∃ x, s.reads x (read n) := by
  classical
  simp [present]

theorem miss {b : ℕ} (hs : Fits (present s) 0 b)
    {l : List ℕ} {c : Pivot} (ok : ∀ m ∈ l, b.testBit (key m c) = true)
    (ex : ∃ m ∈ l, ∃ x, s.reads x (decode m c)) : False := by
  obtain ⟨m,hm,hx⟩ := ex
  have he := seen s (key m c)
  rw [hs.2 _ (ok _ hm),unpack] at he
  exact Bool.false_ne_true (he.mpr hx)

include h
theorem fullCut (i c : Pivot) {b : ℕ}
    (ok : (∑ z, contact k z i) = 4 ∧ ∀ m ∈ bag k i c, b.testBit (key m c) = true) :
    Cut (present s) 0 b :=
  fun hs => miss s hs ok.2 (s.pick h c ok.1)

theorem twoCut (i c e : Pivot) {b : ℕ}
    (ok : c ≠ e ∧ (∑ z, contact k z i) = 5 ∧
      (∀ m ∈ bag k i c, b.testBit (key m c) = true) ∧
      (∀ m ∈ bag k i e, b.testBit (key m e) = true)) : Cut (present s) 0 b := by
  intro hs
  exact (s.quorum h i c e ok.1 ok.2.1).elim (miss s hs ok.2.2.1) (miss s hs ok.2.2.2)

theorem bareCut (c : Pivot) {b : ℕ}
    (ok : ∀ m ∈ bareBag k c, b.testBit (key m c) = true) :
    Cut (present s) 0 b :=
  fun hs => miss s hs ok (s.bare h c)

variable {t : Block} (he : s.block = t)
include he
theorem oneCut (x n : ℕ) {a : ℕ} (ok : a.testBit x = true ∧
    single k t (read x) n = true) : Cut (present s) a 0 := by
  subst t
  intro hs
  obtain ⟨_,hx⟩ := (seen s x).mp (hs.1 _ ok.1)
  exact single_ok s h hx ok.2

theorem pairCut (x y n : ℕ) {a : ℕ} (ok : a.testBit x = true ∧ a.testBit y = true ∧
    reject k t (read x) (read y) n = true) : Cut (present s) a 0 := by
  subst t
  intro hs
  obtain ⟨_,hx⟩ := (seen s x).mp (hs.1 _ ok.1)
  obtain ⟨_,hy⟩ := (seen s y).mp (hs.1 _ ok.2.1)
  exact reject_ok s h hx hy ok.2.2

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort
