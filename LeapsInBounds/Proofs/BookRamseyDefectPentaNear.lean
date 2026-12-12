module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaCross
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {r d : Mat} (h : Laws r d) {i j k : I} {x y z : V}

theorem step5 : ∀ i j, i ≠ j → far i j = false →
    ∃ k l, i ≠ k ∧ k ≠ j ∧ i ≠ l ∧ k ≠ l ∧ j ≠ l ∧
    far k j = true ∧ far i l = true ∧ far k l = true := by decide +kernel
theorem tmem : ∀ i, t i ∈ T := by decide +kernel
theorem tO : ∀ i j, far i j = true → t j ∈ O i := by decide +kernel

theorem diff (ij : i ≠ j) (hx : x ∈ S i) (hy : y ∈ S j) : x ≠ y :=
  (apart i j ij x hx y hy).1

theorem dT (hx : x ∈ S i) (j : I) : x ≠ t j :=
  fun e => noT hx (e.symm ▸ tmem j)

variable {c : I → V} (a : Centers r c)
include h a

theorem near_edge (ne : i ≠ j) (f : far i j = false) : r (c i) (c j) = 0 := by
  rcases h.bit (c i) (c j) with e|e
  · exact e
  obtain ⟨k,l,ik,kj,il,kl,jl,kj1,il1,kl1⟩ := step5 i j ne f
  have neq := diff ik (a.mem i) (a.mem k)
  have cj := far_edge h a kj1
  have il' := far_edge h a il1
  have kl' := far_edge h a kl1
  have it := hitsO h a (tO i l il1)
  have kt := hitsO h a (tO k l kl1)
  have ej := diff jl (a.mem j) (a.mem l)
  have jt := dT (a.mem j) l
  have lt := dT (a.mem l) l
  rcases h.bit (c i) (c k) with b|b
  · obtain ⟨x,hx,hitx⟩ := pos_ct h (show 0 < ct r (c k) (S i) by rw [one h a ik.symm]; decide)
    obtain ⟨y,hy,hity⟩ := pos_ct h (show 0 < ct r (c i) (S k) by rw [one h a ik]; decide)
    have ix := leaves h a hx (by rintro rfl; rw [h.sym,b] at hitx; contradiction)
    have ky := leaves h a hy (by rintro rfl; rw [b] at hity; contradiction)
    have le := dot_le h neq {x,y,c j,c l,t l} (by
      intro w m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl|rfl
      · exact ⟨ix,hitx⟩
      · exact ⟨hity,ky⟩
      · exact ⟨e,cj⟩
      · exact ⟨il',kl'⟩
      · exact ⟨it,kt⟩)
    rw [show ({x,y,c j,c l,t l} : Finset V).card = 5 by
      simp [diff ik hx hy,diff ne hx (a.mem j),diff il hx (a.mem l),dT hx l,
        diff kj hy (a.mem j),diff kl hy (a.mem l),dT hy l,ej,jt,lt]] at le
    omega
  · have le := dot_le h neq {c j,c l,t l} (by
      intro w m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact ⟨e,cj⟩
      · exact ⟨il',kl'⟩
      · exact ⟨it,kt⟩)
    rw [show ({c j,c l,t l} : Finset V).card = 3 by simp [ej,jt,lt]] at le
    omega
#print axioms near_edge

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
