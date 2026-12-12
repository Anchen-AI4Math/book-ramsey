module
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
@[expose] public section


namespace BookRamsey
abbrev Coloring (n : ℕ) := Fin n → Fin n → Bool

def Simple (g : Coloring n) : Prop :=
  (∀ i j, g i j = g j i) ∧ ∀ i, g i i = false

def pages (g : Coloring n) (c : Bool) (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v ≠ i ∧ v ≠ j ∧ g i v = c ∧ g j v = c)

/-- The k distinct page vertices may have arbitrary edges between them. -/
def HasBook (g : Coloring n) (c : Bool) (k : ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ g i j = c ∧ ∃ P ⊆ pages g c i j, P.card = k

theorem book_iff (g : Coloring n) (c : Bool) (k : ℕ) :
    HasBook g c k ↔ ∃ i j, i ≠ j ∧ g i j = c ∧ k ≤ (pages g c i j).card := by
  constructor
  · rintro ⟨i,j,hij,hc,P,hP,rfl⟩
    exact ⟨i,j,hij,hc,Finset.card_le_card hP⟩
  · rintro ⟨i,j,hij,hc,hs⟩
    exact ⟨i,j,hij,hc,Finset.exists_subset_card_eq hs⟩

def Forces (s t n : ℕ) : Prop :=
  ∀ g : Coloring n, Simple g → HasBook g true s ∨ HasBook g false t

noncomputable def Ramsey (s t : ℕ) : ℕ := sInf {n : ℕ | Forces s t n}

-- Row masks in the published graph6 vertex order, generated from seed24.json.
def masks : Array Nat := #[11796976,6820832,13641664,10510208,4243201,8482307,187399,370703,737311,1474622,2949244,5898488,9773146,2773172,5546344,11092688,5412256,10824512,4871809,9743618,2710021,5415947,10831894,4886573]
def seed (i j : Fin 24) := (masks[i.val]!).testBit j.val

set_option maxRecDepth 100000 in
theorem seed_simple : Simple seed := by
  unfold Simple
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem seed_caps : ∀ i j : Fin 24, i ≠ j →
    (pages seed (seed i j) i j).card < (if seed i j then 3 else 10) := by
  decide

theorem seed_avoids : ¬ Forces 3 10 24 := by
  intro h
  rcases h seed seed_simple with hr | hb
  · obtain ⟨i,j,hij,hc,hn⟩ := (book_iff ..).mp hr
    have hh := seed_caps i j hij
    rw [hc] at hh
    exact (Nat.not_le_of_lt hh) hn
  · obtain ⟨i,j,hij,hc,hn⟩ := (book_iff ..).mp hb
    have hh := seed_caps i j hij
    rw [hc] at hh
    exact (Nat.not_le_of_lt hh) hn

#print axioms book_iff
#print axioms seed_avoids
end BookRamsey

