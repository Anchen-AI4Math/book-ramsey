module
public import LeapsInBounds.Proofs.BookRamseyDefectPathNormal

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- A triple records the pivot row mask, followed by the two high
vertices absorbing the central deficit. Representatives are ordered by
the attachment of the first mark. -/
abbrev Choice := ℕ × V × V

local instance : NeZero p.n := ⟨by decide⟩

def choices : List Choice :=
  [(99847,0,21),(99847,3,21),
   (99971,9,15),(99971,9,17),(99971,11,15),(99971,11,17),(99971,13,19),
   (107015,9,15),(107015,9,17),(107015,10,15),(107015,10,17),
   (107015,13,19),(107015,14,19),
   (558599,9,15),(558599,9,16),(558599,11,15),(558599,11,16),
   (558599,13,19),(558599,13,20)]

def colour (s : ℕ) (x : V) := (label x, bit s x)

def shape (s : ℕ) (x y : V) : Prop :=
  (cost s = 1 ∧ label x = 0 ∧ label y = 6) ∨
  (cost s = 0 ∧ ((label x = 2 ∧ label y = 4) ∨ (label x = 3 ∧ label y = 5)))

instance (s : ℕ) (x y : V) : Decidable (shape s x y) := by unfold shape; infer_instance

set_option maxHeartbeats 8000000 in
theorem representatives : ∀ s ∈ masks, ∀ x y : V, shape s x y →
    ∃ t ∈ choices, t.1 = s ∧ colour s t.2.1 = colour s x ∧ colour s t.2.2 = colour s y := by
  decide +kernel

private theorem swap_preserve {s : ℕ} {x y : V} (h : colour s x = colour s y) (w : V) :
    colour s (Equiv.swap x y w) = colour s w := by
  by_cases hx : w = x
  · rw [hx, Equiv.swap_apply_left, h]
  by_cases hy : w = y
  · rw [hy, Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

variable (h : RealizedQuot p A a b)
include h

private theorem find_mark {k : ℕ} (hk : ct (μ a b) k = 1) :
    ∃ w, label w = k ∧ μ a b w = 1 := by
  by_contra! H
  have hz : ct (μ a b) k = 0 := Finset.sum_eq_zero fun w hw =>
    (unit h w).resolve_right (H w (Finset.mem_filter.mp hw).2)
  omega

theorem marks {s : ℕ} (hv : μ a b v = cost s) :
    ∃ x y, shape s x y ∧ μ a b x = 1 ∧ μ a b y = 1 := by
  have hp := positions h
  simp only [List.mem_cons,List.not_mem_nil,or_false,tally,List.cons.injEq,and_true] at hp
  have h6 := (split (μ a b)).2.2.2.2
  rcases hp with hp|hp|hp
  · obtain ⟨x,hx,ex⟩ := find_mark h hp.1
    have he : label v = 6 := by decide +kernel
    exact ⟨x,v,Or.inl ⟨by omega,hx,he⟩,ex,by omega⟩
  · obtain ⟨x,hx,ex⟩ := find_mark h hp.2.2.1
    obtain ⟨y,hy,ey⟩ := find_mark h hp.2.2.2.2.1
    exact ⟨x,y,Or.inr ⟨by omega,Or.inl ⟨hx,hy⟩⟩,ex,ey⟩
  · obtain ⟨x,hx,ex⟩ := find_mark h hp.2.2.2.1
    obtain ⟨y,hy,ey⟩ := find_mark h hp.2.2.2.2.2.1
    exact ⟨x,y,Or.inr ⟨by omega,Or.inr ⟨hx,hy⟩⟩,ex,ey⟩

theorem normal :
    ∃ (b' : V ≃ {u // u ∈ Finset.univ \ lowVertices A}) (t : Choice),
      t ∈ choices ∧ RealizedQuot p A a b' ∧ row b' v = val t.1 ∧
      μ a b' t.2.1 = 1 ∧ μ a b' t.2.2 = 1 := by
  obtain ⟨b₀,s,hs,h₀,hr,hv⟩ := normalize h
  obtain ⟨x,y,hxy,ex,ey⟩ := marks h₀ hv
  obtain ⟨t,ht,hst,hx,hy⟩ := representatives s hs x y hxy
  have ne : label x ≠ label y := by unfold shape at hxy; omega
  have nx : (t.2.1 : V) ≠ y := by
    have hl : label t.2.1 = label x := congrArg Prod.fst hx
    exact fun e => ne (hl.symm.trans (congrArg label e))
  have ny : (t.2.1 : V) ≠ t.2.2 := by
    have hl : label t.2.1 = label x := congrArg Prod.fst hx
    have hm : label t.2.2 = label y := congrArg Prod.fst hy
    exact fun e => ne (hl.symm.trans ((congrArg label e).trans hm))
  have nx' : y ≠ x := fun e => ne (congrArg label e.symm)
  let σ : Equiv.Perm V := (Equiv.swap t.2.2 y).trans (Equiv.swap t.2.1 x)
  have keep (w : V) : colour s (σ w) = colour s w :=
    (swap_preserve hx _).trans (swap_preserve hy _)
  have hk (w : V) : label (σ w) = label w := congrArg Prod.fst (keep w)
  refine ⟨σ.trans b₀,t,ht,relabel h₀ σ hk,?_,?_,?_⟩
  · funext w
    change row b₀ (σ v) (σ w) = _
    rw [fix_v σ hk,hr,hst]
    have he : bit s (σ w) = bit s w := congrArg Prod.snd (keep w)
    rw [val,val,he]
  · change μ a b₀ (Equiv.swap t.2.1 x (Equiv.swap t.2.2 y t.2.1)) = 1
    rw [Equiv.swap_apply_of_ne_of_ne ny nx,Equiv.swap_apply_left,ex]
  · change μ a b₀ (Equiv.swap t.2.1 x (Equiv.swap t.2.2 y t.2.2)) = 1
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne nx.symm nx',ey]

theorem exact_marks {x y : V} (hne : x ≠ y) (hx : μ a b x = 1) (hy : μ a b y = 1)
    (w : V) : μ a b w = if w = x ∨ w = y then 1 else 0 := by
  split
  · rcases ‹w = x ∨ w = y› with rfl|rfl <;> assumption
  next hn =>
    have H := Finset.sum_le_sum_of_subset_of_nonneg (f := μ a b)
      (Finset.subset_univ {w,x,y}) (fun _ _ _ => deficit_nonnegative h.hA _ _)
    rw [Finset.sum_insert (by simpa using hn), Finset.sum_insert (by simp [hne]),
        Finset.sum_singleton,centre_sum h,hx,hy] at H
    have := unit h w
    omega

#print axioms normal
#print axioms exact_marks
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
