module
public import LeapsInBounds.Proofs.BookRamseyDefectPathMarks

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

local instance : NeZero p.n := ⟨by decide⟩

/-- Path reversal exchanges the two blocks of six consecutive vertices,
as well as the leaves. It fixes the pivot and the central deficit row. -/
def rev (x : V) : V :=
  if h : 9 ≤ x.val ∧ x.val < 15 then ⟨x.val + 6, by change _ < 22; omega⟩
  else if h : 15 ≤ x.val ∧ x.val < 21 then ⟨x.val - 6, by change _ < 22; omega⟩
  else x

def flip : Equiv.Perm V := ⟨rev, rev, by intro x; revert x; decide +kernel,
  by intro x; revert x; decide +kernel⟩

def revLow : Equiv.Perm I := Equiv.swap l r

theorem compatible :
    (∀ i j, p.incK (revLow i) (revLow j) = p.incK i j) ∧
    (∀ x i, p.incM (flip x) (revLow i) = p.incM x i) ∧
    revLow c = c ∧ flip v = v := by decide +kernel

def twelve : List Choice :=
  [(99847,0,21),(99847,3,21),
   (99971,9,15),(99971,9,17),(99971,11,17),(99971,13,19),
   (107015,9,15),(107015,9,17),(107015,10,15),(107015,10,17),
   (107015,13,19),(107015,14,19)]

theorem cover : ∀ t ∈ choices, t ∈ twelve ∨
    ∃ u ∈ twelve, flip u.2.1 = t.2.2 ∧ flip u.2.2 = t.2.1 ∧
      ∀ x, val t.1 (flip x) = val u.1 x := by decide +kernel

theorem distinct : ∀ t ∈ twelve, t.2.1 ≠ t.2.2 := by decide +kernel

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem reflected (h : RealizedQuot p A a b) :
    RealizedQuot p A (revLow.trans a) (flip.trans b) := by
  refine ⟨h.hm_bounds,h.hKlen,h.hMlen,h.hA,h.hdeg,?_,?_⟩
  · intro i j
    exact (h.hK_spec (revLow i) (revLow j)).trans (compatible.1 i j)
  · intro i w
    exact (h.hM_spec (revLow i) (flip w)).trans (compatible.2.1 w i)

def Reduced (a : I ≃ {u // u ∈ lowVertices A}) (b : V ≃ {u // u ∈ Finset.univ \ lowVertices A})
    (t : Choice) : Prop :=
  RealizedQuot p A a b ∧ row b v = val t.1 ∧
    ∀ x, μ a b x = if x = t.2.1 ∨ x = t.2.2 then 1 else 0

theorem reduce (h : RealizedQuot p A a b) :
    ∃ t ∈ twelve, ∃ a' b', Reduced (A := A) a' b' t := by
  obtain ⟨b₀,t,ht,h₀,hr,hx,hy⟩ := normal h
  rcases cover t ht with he | ⟨u,hu,ex,ey,eu⟩
  · exact ⟨t,he,a,b₀,h₀,hr,exact_marks h₀ (distinct _ he) hx hy⟩
  · refine ⟨u,hu,revLow.trans a,flip.trans b₀,reflected h₀,?_,
      exact_marks (reflected h₀) (distinct _ hu) ?_ ?_⟩
    · funext x
      change row b₀ (flip v) (flip x) = _
      rw [compatible.2.2.2,hr,eu]
    · change deficit 2 9 A (a (revLow c)).1 (b₀ (flip u.2.1)).1 = 1
      rw [compatible.2.2.1,ex]
      exact hy
    · change deficit 2 9 A (a (revLow c)).1 (b₀ (flip u.2.2)).1 = 1
      rw [compatible.2.2.1,ey]
      exact hx

#print axioms reduce
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
