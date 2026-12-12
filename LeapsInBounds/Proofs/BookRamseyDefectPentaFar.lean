module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaNear
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {r d : Mat} (h : Laws r d) {i j k : I} {x y z : V}

theorem partition : ∀ z, z ∈ T ∨ ∃ k, z ∈ S k := by decide +kernel
theorem far_sym : ∀ i j, far i j = far j i := by decide +kernel
theorem far_ne (f : far i j = true) : i ≠ j := by rintro rfl; simp [far_self] at f
theorem far_O : ∀ i j, far i j = true → Disjoint (O i) (O j) := by decide +kernel
theorem fifth : ∀ i j, far i j = true → ∃ k, i ≠ k ∧
    ∀ l, l = k ∨ (far i l = true ∧ far j l = false) ∨
      (far j l = true ∧ far i l = false) := by decide +kernel

variable {c : I → V} (a : Centers r c)
include h a

theorem matc (f : far i j = false) : r (c i) (c j) = 0 := by
  by_cases e : i = j
  · rw [e,h.loop]
  · exact near_edge h a e f

theorem force (f : far i k = true) (m : x ∈ S k) (e : r (c i) x = 1) : x = c k := by
  by_contra no
  have le : ({x,c k} : Finset V) ⊆ ((S k).filter fun w => r (c i) w = 1) := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨m,e⟩
    · exact Finset.mem_filter.mpr ⟨a.mem k,far_edge h a f⟩
  have u := Finset.card_le_card le
  have v := one h a (far_ne f)
  rw [ct_card h] at v
  simp [no] at u
  omega

theorem far_def (f : far i j = true) : 1 ≤ d (c i) (c j) := by
  obtain ⟨k,ik,hs⟩ := fifth i j f
  have only (w : V) (wi : r (c i) w = 1) (wj : r (c j) w = 1) : w ∈ S k := by
    rcases partition w with m|⟨l,m⟩
    · rw [hitsT h a m] at wi wj
      have u : w ∈ O i := by split at wi <;> first | assumption | contradiction
      have v : w ∈ O j := by split at wj <;> first | assumption | contradiction
      exact False.elim (Finset.disjoint_left.mp (far_O i j f) u v)
    rcases hs l with rfl|⟨b,e⟩|⟨b,e⟩
    · exact m
    · rw [force h a b m wi,matc h a e] at wj; contradiction
    · rw [force h a b m wj,matc h a e] at wi; contradiction
  have le : dot r (c i) (c j) ≤ 1 := by
    calc
      _ ≤ ∑ w, if w ∈ S k then r (c i) w else 0 := by
        refine Finset.sum_le_sum fun w _ => ?_
        rcases h.bit (c i) w with e|e
        · simp [e]
        rcases h.bit (c j) w with g|g
        · split <;> simp [e,g]
        simp [only w e g,e,g]
      _ = 1 := by rw [← Finset.sum_filter]; simpa [ct] using one h a ik
  obtain ⟨ne,hc⟩ := apart _ _ (far_ne f) _ (a.mem i) _ (a.mem j)
  have u := h.cap _ _ ne
  rw [hc,far_edge h a f] at u
  omega
#print axioms far_def

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
