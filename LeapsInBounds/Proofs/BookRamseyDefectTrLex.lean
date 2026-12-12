module
public import LeapsInBounds.Proofs.BookRamseyDefectTrInside
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
open LeapsInBounds.Proofs.IncidenceCuts
open Model
variable {r d : Mat} {k : Form} {t : Block}

namespace Orbit
abbrev Edges := List (Slot × Slot)
def order : Edges := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

def score (t : Block) : Edges → ℕ
  | [] => 0
  | (x,y)::es => (if t x y = 1 then 2^es.length else 0) + score t es

theorem score_lt (s : Block) (l) : score s l < 2^l.length := by
  induction l with
  | nil => simp [score]
  | cons xy es ih =>
    obtain ⟨x,y⟩ := xy
    rw [score,List.length_cons,pow_succ]
    split <;> omega

def Better (u : Slot → Slot) (a b : ℕ) : Edges → Bool
  | [] => false
  | (x,y)::es =>
    let i := idx x y
    let j := idx (u x) (u y)
    (a.testBit i && b.testBit j) ||
      ((i == j || a.testBit i || b.testBit j) && Better u a b es)

theorem decrease (h : Model k t) {u a b es} (hs : Fits (flags t) a b)
    (ok : Better u a b es = true) :
    score (fun x y => t (u x) (u y)) es < score t es := by
  induction es with
  | nil => contradiction
  | cons xy es ih =>
    obtain ⟨x,y⟩ := xy
    have left (ha : a.testBit (idx x y) = true) := (h.flag x y).mp (hs.1 _ ha)
    have right (hb : b.testBit (idx (u x) (u y)) = true) : t (u x) (u y) ≠ 1 := by
      intro e
      have := (h.flag _ _).mpr e
      rw [hs.2 _ hb] at this
      contradiction
    simp only [Better,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rw [score,score]
    rcases ok with ⟨ha,hb⟩ | ⟨hc,ht⟩
    · rw [if_pos (left ha),if_neg (right hb)]
      have := score_lt (fun x y => t (u x) (u y)) es
      omega
    · have := ih ht
      rcases hc with (he|ha)|hb
      · have e : t x y = 1 ↔ t (u x) (u y) = 1 := by
          rw [← h.flag,← h.flag,he]
        simp only [e]
        omega
      · rw [if_pos (left ha)]
        exact add_lt_add_of_le_of_lt (by split <;> simp) this
      · rw [if_neg (right hb)]
        exact add_lt_add_of_le_of_lt (Nat.zero_le _) this

def Stable (k : Form) (t : Block) : Prop :=
  ∀ (u : Slot → Slot) (v : Pivot → Pivot),
    (∀ i j, u i = u j → i = j) → (∀ i j, v i = v j → i = j) →
    (∀ x i, contact k (u x) (v i) = contact k x i) →
    score t order ≤ score (fun x y => t (u x) (u y)) order

theorem minimum (s : Layout r k) : ∃ l : Layout r k, Stable k l.block := by
  classical
  have ex : ∃ n, ∃ l : Layout r k, score l.block order = n := ⟨_,s,rfl⟩
  obtain ⟨l,hl⟩ := Nat.find_spec ex
  refine ⟨l,?_⟩
  intro u v hu hv hc
  let e := Equiv.ofBijective u ((Fintype.bijective_iff_injective_and_card u).mpr
      ⟨fun _ _ => hu _ _,rfl⟩)
  let p' := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr
      ⟨fun _ _ => hv _ _,rfl⟩)
  let m : Layout r k := ⟨p'.trans l.piv,e.trans l.e,fun i j =>
    (l.hits (v i) (u j)).trans (hc j i)⟩
  rw [hl]
  exact Nat.find_min' ex ⟨m,rfl⟩

theorem symCut (h : Model k t) (st : Stable k t) {a b} (u : Slot → Slot) (v : Pivot → Pivot)
    (ok : (∀ i j, u i = u j → i = j) ∧ (∀ i j, v i = v j → i = j) ∧
      (∀ x i, contact k (u x) (v i) = contact k x i) ∧ Better u a b order = true) :
    Cut (flags t) a b := by
  intro hs
  exact (decrease h hs ok.2.2.2).not_ge (st u v ok.1 ok.2.1 ok.2.2.1)
end Orbit
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
