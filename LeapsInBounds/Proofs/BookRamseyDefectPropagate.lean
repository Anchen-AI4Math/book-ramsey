module

@[expose] public section
namespace LeapsInBounds.Proofs.IncidenceCuts

/-- The two masks prescribe positive and negative facts about a family of
binary incidence counts. No finite-width arithmetic is assumed. -/
def Fits (r : Nat → Bool) (a b : Nat) : Prop :=
  (∀ k, a.testBit k = true → r k = true) ∧ (∀ k, b.testBit k = true → r k = false)

def Cut (r : Nat → Bool) (a b : Nat) : Prop := ¬ Fits r a b

variable {r : Nat → Bool} {a b c d : Nat}

theorem Fits.empty (r : Nat → Bool) : Fits r 0 0 := by simp [Fits]

theorem Fits.take (h : Fits r a b) (hc : c &&& a = c) (hd : d &&& b = d) : Fits r c d := by
  constructor
  · intro k hk
    apply h.1
    have H := congrArg (fun x : Nat => x.testBit k) hc
    simpa [Nat.testBit_and,hk] using H
  · intro k hk
    apply h.2
    have H := congrArg (fun x : Nat => x.testBit k) hd
    simpa [Nat.testBit_and,hk] using H

theorem Fits.pos (h : Fits r a b) {k} (hk : r k = true) : Fits r (a ||| 2^k) b := by
  refine ⟨fun j hj => ?_,h.2⟩
  rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hj
  rcases hj with h'|h'
  · exact h.1 j h'
  · have : k = j := by simpa [eq_comm] using h'
    exact this ▸ hk

theorem Fits.neg (h : Fits r a b) {k} (hk : r k = false) : Fits r a (b ||| 2^k) := by
  refine ⟨h.1,fun j hj => ?_⟩
  rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hj
  rcases hj with h'|h'
  · exact h.2 j h'
  · have : k = j := by simpa [eq_comm] using h'
    exact this ▸ hk

abbrev Steps := List (Nat × Nat × Nat)

/-- Each hint names a previously proved forbidden pattern and an incidence
index. Check containment before forcing the opposite value of the bit.
All masks and pivot choices are untrusted. -/
def check (a b : Nat) : Steps → Bool
  | [] => false
  | (k,c,d) :: rest =>
    if c &&& a == c then
      if d &&& b == d then true
      else if d &&& (b ||| 2^k) == d then check (a ||| 2^k) b rest
      else false
    else if c &&& (a ||| 2^k) == c && d &&& b == d then check a (b ||| 2^k) rest
    else false

def Known (r : Nat → Bool) : Steps → Prop
  | [] => True
  | (_,c,d) :: rest => Cut r c d ∧ Known r rest

theorem nil (r : Nat → Bool) : Known r [] := trivial
theorem add (k : Nat) {s} (h : Cut r c d) (hs : Known r s) : Known r ((k,c,d) :: s) :=
  ⟨h,hs⟩

theorem propagate {s : Steps} (hs : Known r s) (hc : check a b s = true) : Cut r a b := by
  induction s generalizing a b with
  | nil => simp [check] at hc
  | cons t ts ih =>
    obtain ⟨k,c,d⟩ := t
    obtain ⟨bad,hrest⟩ := (show Cut r c d ∧ Known r ts from hs)
    intro h
    rw [check] at hc
    split at hc
    · rename_i hca
      have h1 := eq_of_beq hca
      split at hc
      · rename_i hdb
        exact bad (h.take h1 (eq_of_beq hdb))
      split at hc
      · rename_i hd
        cases hv : r k with
        | true => exact ih hrest hc (h.pos hv)
        | false => exact bad ((h.neg hv).take h1 (eq_of_beq hd))
      contradiction
    · split at hc
      · rename_i hab
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hab
        cases hv : r k with
        | true => exact bad ((h.pos hv).take (eq_of_beq h1) (eq_of_beq h2))
        | false => exact ih hrest hc (h.neg hv)
      contradiction

end LeapsInBounds.Proofs.IncidenceCuts
