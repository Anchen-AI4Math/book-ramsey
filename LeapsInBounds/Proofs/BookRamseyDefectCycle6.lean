module
public import LeapsInBounds.Proofs.BookRamseyDefectTriplePath
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


variable {r : Mat} {a b c : V}
abbrev I := Fin 6
def link (i j : I) : ℤ := if j = i+1 ∨ i = j+1 then 1 else 0

structure Ring6 (r : Mat) where
  e : I ≃ {z // z ∈ E}
  next : ∀ i : I, r (e i).1 (e (i+1)).1 = 1

theorem nameRing (x u y p q v : V) (he : E = {x,u,y,p,q,v}) (h₁ : r x u = 1)
    (h₂ : r u y = 1) (h₃ : r y p = 1) (h₄ : r p q = 1) (h₅ : r q v = 1) (h₆ : r v x = 1) :
    Nonempty (Ring6 r) := by
  let w : I → {z // z ∈ E} := ![⟨x,by simp [he]⟩,⟨u,by simp [he]⟩,⟨y,by simp [he]⟩,
    ⟨p,by simp [he]⟩,⟨q,by simp [he]⟩,⟨v,by simp [he]⟩]
  have hs : Function.Surjective w := by
    rintro ⟨i,hi⟩
    rw [he] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
  have hb := (Fintype.bijective_iff_surjective_and_card w).mpr ⟨hs,by
    rw [Fintype.card_fin,Fintype.card_coe,cardE]⟩
  refine ⟨⟨Equiv.ofBijective w hb,fun i => ?_⟩⟩
  change r (w i).1 (w (i+1)).1 = 1
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆

namespace Frame
variable (h : Frame r)
include h

theorem not_eq (he : r a b = 1) : a ≠ b := by
  intro H
  subst b
  rw [h.loop] at he
  omega

theorem two (ha : a ∈ E) :
    ∃ b ∈ E, ∃ c ∈ E, b ≠ c ∧ r a b = 1 ∧ r a c = 1 := by
  let s := E.filter fun i => r a i = 1
  have hs : (s.card : ℤ) = ct r a E := by
    unfold s
    rw [Finset.card_filter,Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by rcases h.bit a i with h|h <;> simp [h]
  rw [(h.empty ha).1] at hs
  obtain ⟨b,c,hb,hc⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp (show b ∈ s by simp [hc])
  obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp (show c ∈ s by simp [hc])
  exact ⟨b,h₁,c,h₃,hb,h₂,h₄⟩

theorem advance (ha : a ∈ E) (b : V) : ∃ c ∈ E, c ≠ b ∧ r a c = 1 := by
  obtain ⟨x,hx,y,hy,hn,h₁,h₂⟩ := h.two ha
  by_cases he : x = b
  · exact ⟨y,hy,by rw [← he];exact Ne.symm hn,h₂⟩
  exact ⟨x,hx,he,h₁⟩

theorem saturated (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) (hn : b ≠ c)
    (hab : r a b = 1) (hac : r a c = 1) {z} (hz : z ∈ E) (hz' : z ≠ b) (hz'' : z ≠ c) :
    r a z = 0 := by
  have hs : ({z,b,c} : Finset V) ⊆ E := Finset.insert_subset hz (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))
  have H := Finset.sum_le_sum_of_subset_of_nonneg (f := r a) hs (fun _ _ _ => h.nn _ _)
  change _ ≤ ct r a E at H
  rw [Finset.sum_insert (by simp [hz',hz'']),Finset.sum_insert (by simp [hn]),
    Finset.sum_singleton,(h.empty ha).1] at H
  have := h.nn a z
  omega

set_option maxHeartbeats 900000 in
theorem ring : Nonempty (Ring6 r) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < E.card by rw [cardE];decide)
  obtain ⟨u,hu,v,hv,uv,xu,xv⟩ := h.two hx
  have ux := (h.sym u x).trans xu
  have vx := (h.sym v x).trans xv
  have x_u := h.not_eq xu
  have x_v := h.not_eq xv
  obtain ⟨y,hy,yx,uy⟩ := h.advance hu x
  have u_y := h.not_eq uy
  have yv : y ≠ v := fun he => by
    have H := h.triangle hu hx hv ux xv
    rw [he] at uy
    omega
  let B : Finset V := {x,u,y,v}
  have bs : B ⊆ E := Finset.insert_subset hx (Finset.insert_subset hu (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hv)))
  have bc : B.card = 4 := by
    unfold B
    rw [Finset.card_insert_of_notMem (by simp [x_u,Ne.symm yx,x_v]),
      Finset.card_insert_of_notMem (by simp [u_y,uv]),Finset.card_pair yv]
  obtain ⟨p,q,pq,hpq⟩ := Finset.card_eq_two.mp (show (E \ B).card = 2 by
    rw [Finset.card_sdiff_of_subset bs,bc,cardE])
  have he : E = {x,u,y,v,p,q} := by
    rw [← Finset.union_sdiff_of_subset bs,hpq]
    ext i
    simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,or_assoc]
  have remain (z) (hz : z ∈ E \ B) :
      z ∈ E ∧ z ≠ x ∧ z ≠ u ∧ z ≠ y ∧ z ≠ v ∧ r z x = 0 ∧ r z u = 0 := by
    obtain ⟨hi,hj⟩ := Finset.mem_sdiff.mp hz
    simp only [B,Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    refine ⟨hi,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2,?_,?_⟩
    · rw [h.sym]; exact h.saturated hx hu hv uv xu xv hi hj.2.1 hj.2.2.2
    · rw [h.sym]; exact h.saturated hu hx hy (Ne.symm yx) ux uy hi hj.1 hj.2.2.1
  obtain ⟨hp,px,pu,py,pv,hpx,hpu⟩ := remain p (by simp [hpq])
  obtain ⟨hq,qx,qu,qy,qv,hqx,hqu⟩ := remain q (by simp [hpq])
  have sum (z) (hz : z ∈ E) : r z x + r z u + r z y + r z v + r z p + r z q = 2 := by
    have H := (h.empty hz).1
    rw [ct,he, Finset.sum_insert (by simp [x_u,Ne.symm yx,x_v,Ne.symm px,Ne.symm qx]),
      Finset.sum_insert (by simp [u_y,uv,Ne.symm pu,Ne.symm qu]),
      Finset.sum_insert (by simp [yv,Ne.symm py,Ne.symm qy]),
      Finset.sum_insert (by simp [Ne.symm pv,Ne.symm qv]),
      Finset.sum_insert (by simp [pq]),Finset.sum_singleton] at H
    omega
  have sp := sum p hp
  have sq := sum q hq
  have sy := sum y hy
  have sv := sum v hv
  rw [h.loop,h.sym p y,h.sym p v] at sp
  rw [h.loop,h.sym q y,h.sym q v,h.sym q p] at sq
  rw [h.loop,h.sym y u] at sy
  rw [h.loop] at sv
  have := h.nn y x
  have := h.nn y v
  have := h.nn v u
  have := h.nn v y
  have := h.bit p q
  rcases h.bit y p with h0|h1
  · refine nameRing x u y q p v ?_ xu uy (by omega) ?_ ?_ vx
    · rw [he]; ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm,or_comm,or_assoc]
    · rw [h.sym];omega
    · rw [h.sym];omega
  · refine nameRing x u y p q v ?_ xu uy h1 (by omega) ?_ vx
    · rw [he]; ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm,or_comm,or_assoc]
    · rw [h.sym];omega

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor
