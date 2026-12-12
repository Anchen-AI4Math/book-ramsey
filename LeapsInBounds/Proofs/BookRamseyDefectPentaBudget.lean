module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaFar
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {r d : Mat} (h : Laws r d) {i j k : I} {x y z : V}

theorem pairFar : ∀ i j, far i j = true → ∃ k, j ≠ k ∧ far i k = true := by decide +kernel
theorem someFar : ∀ i, ∃ j, far i j = true := by decide +kernel
theorem col_ne : ∀ i j, i ≠ j → ∀ u ∈ S i, u ∉ col j := by decide +kernel
theorem uniqueT : ∀ i x, (∀ j, far i j = false → x ∈ col j) → x = t i := by
  decide +kernel
theorem triple_in : ∀ i j, far i j = true → ∀ u ∈ S j,
    u ∈ col j ∧ u ∉ col i := by decide +kernel

variable {c : I → V} (a : Centers r c)
include h a

omit h in
theorem avoid_far (f : far i j = true) (e : far i k = false) : c j ∉ col k := by
  have ne : j ≠ k := by rintro rfl; simp [e] at f
  exact col_ne _ _ ne _ (a.mem j)

theorem total (i j : I) : ∑ z ∈ Finset.univ \ col j, d (c i) z = 2 := by
  have e := Finset.sum_sdiff (f := d (c i)) (Finset.subset_univ (col j))
  have w := h.dc i _ (a.mem i) j
  unfold ct at w
  rw [w,h.dr _ _ (a.mem i)] at e
  omega

theorem far_eq (f : far i j = true) : d (c i) (c j) = 1 := by
  obtain ⟨k,jk,g⟩ := pairFar i j f
  have sub : ({c j,c k} : Finset V) ⊆ Finset.univ \ col i := by
    intro w m
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl|rfl
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,avoid_far a f (far_self i)⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,avoid_far a g (far_self i)⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg sub (f := d (c i)) (fun _ _ _ => h.nn _ _)
  rw [total h a, Finset.sum_pair (diff jk (a.mem j) (a.mem k))] at le
  have l := far_def h a f
  have m := far_def h a g
  omega

theorem tight (i : I) : 1 ≤ d (c i) (t i) := by
  have pos : ∃ x ∈ col i, 0 < d (c i) x := by
    by_contra! no
    have le := Finset.sum_nonpos no
    have v := h.dc i _ (a.mem i) i
    unfold ct at v
    omega
  obtain ⟨x,hx,dx⟩ := pos
  obtain ⟨j,f⟩ := someFar i
  obtain ⟨k,jk,g⟩ := pairFar i j f
  have xj : x ≠ c j := fun e => avoid_far a f (far_self i) (e ▸ hx)
  have xk : x ≠ c k := fun e => avoid_far a g (far_self i) (e ▸ hx)
  suffices x = t i by subst x; omega
  apply uniqueT
  intro l e
  by_contra no
  have sub : ({x,c j,c k} : Finset V) ⊆ Finset.univ \ col l := by
    intro w m
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,no⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,avoid_far a f e⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,avoid_far a g e⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg sub (f := d (c i)) (fun _ _ _ => h.nn _ _)
  rw [total h a,Finset.sum_insert (by simp [xj,xk]),Finset.sum_pair (diff jk (a.mem j) (a.mem k)),
    far_eq h a f,far_eq h a g] at le
  omega

#print axioms tight

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
