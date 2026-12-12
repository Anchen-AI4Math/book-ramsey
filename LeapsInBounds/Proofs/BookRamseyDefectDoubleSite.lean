module
public import LeapsInBounds.Proofs.BookRamseyDefectProjected
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


open LeapsInBounds.Proofs.DoubleProjection

variable {r d : Mat}

structure Site (r : Mat) where
  e : I ≃ {z // z ∈ E}
  f : C ≃ {z // z ∈ F r X}
  g : C ≃ {z // z ∈ F r Y}
  he : ∀ i, flags r (e i).1 = patternE false i
  hf : ∀ i, lab (f i).1 = 2^i.val
  hg : ∀ i, lab (g i).1 = 2^i.val

theorem Frame.site (h : Frame r d) : Nonempty (Site r) := by
  obtain ⟨e,_,he⟩ := h.pairs
  obtain ⟨f,hf⟩ := h.layoutF inX
  obtain ⟨g,hg⟩ := h.layoutF inY
  exact ⟨⟨e,f,g,he,hf,hg⟩⟩

def ei (i : ℕ) : I := ⟨(i-2)%6, Nat.mod_lt _ (by decide)⟩
def fi (i : ℕ) : C := ⟨(i-8)%3, Nat.mod_lt _ (by decide : 0 < 3)⟩

namespace Site

variable (s : Site r) (h : Frame r d)

def point (i : ℕ) : V :=
  if i = 0 then X else if i = 1 then Y else if i < 8 then (s.e (ei i)).1
  else if i < 11 then (s.f (fi i)).1 else (s.g (fi i)).1

def tab (i j : ℕ) := r (s.point i) (s.point j)

theorem empty (i : ℕ) (hi : 2 ≤ i) (hi' : i < 8) : s.point i ∈ E := by
  rw [point,if_neg (by omega),if_neg (by omega),if_pos hi']
  exact (s.e _).2

theorem first (i : ℕ) (hi : 8 ≤ i) (hi' : i < 11) : s.point i ∈ F r X := by
  rw [point,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos hi']
  exact (s.f _).2

theorem last (i : ℕ) (hi : 11 ≤ i) : s.point i ∈ F r Y := by
  rw [point,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact (s.g _).2

def tag (i : ℕ) := if i = 0 then 3 else if i = 1 then 5 else if i < 8 then 0 else 2^(fi i).val

theorem label (i : ℕ) : lab (s.point i) = tag i := by
  unfold point tag
  split
  · decide +kernel
  split
  · decide +kernel
  split
  · exact (show ∀ z ∈ E, lab z = 0 by decide +kernel) _ (s.e _).2
  split
  · exact s.hf _
  · exact s.hg _

theorem deg (i : ℕ) (hi : 2 ≤ i) (hi' : i < 14) :
    p.highDegree (s.point i) = (degree i : ℤ) := by
  change 9 - (bitCountN p.m (lab (s.point i)) : ℤ) = _
  rw [s.label]
  exact (show ∀ j : Fin 14, 2 ≤ j.val → 9 - (bitCountN p.m (tag j.val) : ℤ) =
    (degree j.val : ℤ) by decide +kernel) ⟨i,hi'⟩ hi

theorem fs (x) (e : C ≃ {i // i ∈ F r x}) (u : V → ℤ) :
    (∑ z ∈ F r x, u z) = ∑ i : Fin 3, u (e i).1 := by
  change _ = ∑ i : C, u (e i).1
  rw [e.sum_comp (fun z => u z.1), ← Finset.sum_attach]
  rfl

theorem eSum6 (u : V → ℤ) :
    (∑ i ∈ Finset.range 6, u (s.point (i+2))) = ∑ j ∈ E, u j := by
  rw [eSum s.e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_succ,
    Fin.sum_univ_zero, zero_add, add_zero, add_assoc]
  rfl

include h
set_option maxHeartbeats 800000 in
theorem sum_le (u : V → ℤ) (hu : ∀ i, 0 ≤ u i) :
    (∑ i ∈ Finset.range 14, u (s.point i)) ≤ ∑ j, u j := by
  have heq : (∑ i ∈ Finset.range 14, u (s.point i)) = u X + u Y +
      (∑ z ∈ E, u z) + (∑ z ∈ F r X, u z) + (∑ z ∈ F r Y, u z) := by
    rw [eSum s.e,fs X s.f,fs Y s.g]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_succ,
      Fin.sum_univ_zero, zero_add, add_zero, add_assoc]
    rfl
  have H := Finset.sum_le_sum_of_subset_of_nonneg (f := u)
    (Finset.union_subset (show F r X ⊆ S from fxsub _) (show F r Y ⊆ S from fxsub _))
    (fun _ _ _ => hu _)
  rw [Finset.sum_union h.disjointF] at H
  rw [heq,partition,P,Finset.sum_insert (by decide),Finset.sum_singleton]
  omega

theorem inj : Set.InjOn s.point (↑(Finset.range 14) : Set ℕ) := by
  intro i hi j hj he
  by_contra hn
  let u := fun z => if z = s.point i then (1 : ℤ) else 0
  have hu (z) : 0 ≤ u z := by unfold u; split <;> omega
  have hs : ({i,j} : Finset ℕ) ⊆ Finset.range 14 := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> assumption
  have H := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => u (s.point k))
    hs (fun _ _ _ => hu _)).trans (s.sum_le h u hu)
  rw [Finset.sum_insert (by simp [hn]),Finset.sum_singleton, ← he] at H
  simp [u] at H

end Site
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles
