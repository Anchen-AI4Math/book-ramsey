module
public import LeapsInBounds.Proofs.BookRamseyDefectTrDuel
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Duel
inductive Branch where
  | node (i c : Pivot) (codes : ℕ) (subs : List Branch)

abbrev Supply := Pivot → Pivot → List ℕ

def Covers (k : Form) (g : Supply) : Prop :=
  ∀ i c, (∑ z, contact k z i) = 4 → bag k i c = g i c

def leaf (k : Form) (t : Block) (prev : List Trace) (w : Trace) (code : ℕ) : Bool :=
  if code >>> 33 == 0 then single k t w code
  else match prev[(code >>> 33)-1]? with
    | none => false
    | some z => reject k t w z code

def scan (k : Form) (t : Block) (prev : List Trace) (c : Pivot)
    (sub : ℕ → Trace → Bool) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | m::ms, codes, j =>
    let code := codes % 137438953472
    let w := decode m c
    if code == 0 then
      sub j w && scan k t prev c sub ms (codes >>> 37) (j+1)
    else leaf k t prev w code && scan k t prev c sub ms (codes >>> 37) j

def test (k : Form) (t : Block) (g : Supply) : ℕ → List Trace → Branch → Bool
  | 0, _, _ => false
  | n+1, prev, .node i c codes subs =>
    decide ((∑ z, contact k z i) = 4) &&
    scan k t prev c (fun j w => match subs[j]? with
      | none => false
      | some b => test k t g n (w::prev) b) (g i c) codes 0

variable {r d : Mat} {k : Form}
variable (s : Layout r k) (h : Frame r d)

def Present (ws : List Trace) := ∀ z ∈ ws, ∃ x, s.reads x z

include h

theorem leaf_ok {prev} (hp : Present s prev) {x w} (hx : s.reads x w)
    {code} (ht : leaf k s.block prev w code = true) : False := by
  unfold leaf at ht
  split at ht
  · exact single_ok s h hx ht
  split at ht
  · contradiction
  rename_i _ z hz
  obtain ⟨y,hy⟩ := hp z (List.mem_of_getElem? hz)
  exact reject_ok s h hx hy ht

theorem scan_ok {prev} (hp : Present s prev) (c) (sub : ℕ → Trace → Bool)
    (hs : ∀ j w, (∃ x, s.reads x w) → sub j w = true → False)
    (ms : List ℕ) (codes j) (ht : scan k s.block prev c sub ms codes j = true) :
    ∀ m ∈ ms, (∃ x, s.reads x (decode m c)) → False := by
  induction ms generalizing codes j with
  | nil => simp
  | cons a as ih =>
    intro m hm hv
    simp only [scan] at ht
    split at ht
    · obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp ht
      rcases List.mem_cons.mp hm with he|he
      · subst m
        exact hs j _ hv hh
      exact ih _ _ ht m he hv
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp ht
    rcases List.mem_cons.mp hm with he|he
    · subst m
      obtain ⟨x,hx⟩ := hv
      exact leaf_ok s h hp hx hh
    exact ih _ _ ht m he hv

theorem test_ok {g} (hg : Covers k g) (n : ℕ) {prev} (hp : Present s prev)
    (tree : Branch) (ht : test k s.block g n prev tree = true) : False := by
  induction n generalizing prev tree with
  | zero => contradiction
  | succ n ih =>
    cases tree with
    | node i c codes subs =>
      rw [test] at ht
      obtain ⟨hi,ht⟩ := Bool.and_eq_true_iff.mp ht
      have hc := of_decide_eq_true hi
      obtain ⟨m,hm,hv⟩ := s.pick h c hc
      rw [hg _ _ hc] at hm
      refine scan_ok s h hp c _ ?_ _ _ _ ht m hm hv
      intro j w hw hsub
      split at hsub
      · contradiction
      refine ih ?_ _ hsub
      intro z hz
      rcases List.mem_cons.mp hz with he|he
      · exact he.symm ▸ hw
      exact hp z he

theorem excludes {g} (hg : Covers k g) (t : Block) (tree : Branch)
    (ht : test k t g 9 [] tree = true) : s.block ≠ t := by
  intro he
  subst t
  exact test_ok s h hg 9 (by simp [Present]) tree ht

end Duel
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
