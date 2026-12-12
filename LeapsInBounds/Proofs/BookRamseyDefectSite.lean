module
public import LeapsInBounds.Proofs.BookRamseyDefectCore
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple

variable {r d : Mat}

/-- A small quotient determined by incidences. The unlisted seven members
of Z remain interchangeable for all the inequalities below. -/
structure Site (r : Mat) where
  n : V
  n' : V
  t : V
  t' : V
  u : V
  u' : V
  c : V
  j : V
  j' : V
  p : V
  p' : V
  l : V
  l' : V
  z : V
  hn : n ≠ n'
  hN : N r = {n,n'}
  ht : t ≠ t'
  hT : T r = {t,t'}
  hu : u ≠ u'
  hU : U r = {u,u'}
  hc : c ≠ j
  hc' : c ≠ j'
  hj : j ≠ j'
  hB : B = {c,j,j'}
  hp : p ≠ p'
  hP : P = {p,p'}
  hl : l ≠ l'
  hL : L r = {l,l'}
  hz : z ∈ Z r
  nt : r n t = 1
  tt : r t t' = 1
  cj : r c j = 1
  cj' : r c j' = 1
  jj : r j j' = 0
  jz : r j z = 1
  tu : r t u = 1
  tu' : r t' u' = 1
  tp : r t p = 1
  tp' : r t' p' = 1
  ul : r u l = 1
  ul' : r u' l' = 1
  jp : r j p = 1
  jp' : r j' p' = 1

namespace Frame
variable (h : Frame r d)
include h

theorem pick {s : Finset V} {i} (hc : 0 < ct r i s) : ∃ j ∈ s, r i j = 1 := by
  by_contra! H
  have he : ct r i s = 0 := Finset.sum_eq_zero fun j hj => (h.bit i j).resolve_right (H j hj)
  omega

theorem matching {s w : Finset V} {i j}
    (hij : i ≠ j) (hi : i ∈ w) (hj : j ∈ w) (hs : card s = 2)
    (h1 : ct r i s = 1) (h2 : ct r j s = 1)
    (hw : ∀ a ∈ s, ct r a w = 1) :
    ∃ a b, a ≠ b ∧ s = {a,b} ∧ r i a = 1 ∧ r j b = 1 := by
  obtain ⟨a,ha,h₁⟩ := h.pick (show 0 < ct r i s by omega)
  obtain ⟨b,hb,h₂⟩ := h.pick (show 0 < ct r j s by omega)
  have hn : a ≠ b := by
    rintro rfl
    have H := Finset.sum_le_sum_of_subset_of_nonneg (f := r a)
      (show ({i,j} : Finset V) ⊆ w by
        intro k hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl <;> assumption) (fun _ _ _ => h.nnr _ _)
    change ct r a {i,j} ≤ ct r a w at H
    rw [ct2 rfl hij, hw a ha, h.sym a i, h.sym a j,h₁,h₂] at H
    omega
  exact ⟨a,b,hn,(Finset.eq_of_subset_of_card_le (show ({a,b} : Finset V) ⊆ s by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> assumption)
    (by rw [Finset.card_pair hn]; unfold card at hs; omega)).symm,h₁,h₂⟩

theorem fb (i) (hi : i ∈ F r) : ct r i B = 1 := by
  have H := h.balance i
  rw [(h.Fcount i hi).1, h.sym i v] at H
  rcases Finset.mem_union.mp hi with hp|hl
  · rw [if_neg (not_or.mpr ⟨Finset.disjoint_right.mp EP hp,Finset.disjoint_left.mp PS hp⟩),
      h.vp i hp] at H
    omega
  · rw [if_pos (Or.inr (lr_sub hl)), (Finset.mem_filter.mp hl).2] at H
    omega

theorem label_b {p q : V} (hp : p ≠ q) (he : P = {p,q}) :
    ∃ c j k, c ≠ j ∧ c ≠ k ∧ j ≠ k ∧ B = {c,j,k} ∧
    r c j = 1 ∧ r c k = 1 ∧ r j k = 0 ∧ r j p = 1 ∧ r k q = 1 := by
  obtain ⟨c,j,k,hc,hc',hj,hB,h₁,h₂,h₃⟩ := h.Bpath
  have C := h.bshape c (by simp [hB])
  have A := h.bshape j (by simp [hB])
  have D := h.bshape k (by simp [hB])
  have X := h.fb p (Finset.mem_union_left _ (by simp [he] : p ∈ P))
  have Y := h.fb q (Finset.mem_union_left _ (by simp [he] : q ∈ P))
  rw [ct3 hB hc hc' hj, h.loop,h₁,h₂,ct2 he hp] at C
  rw [ct3 hB hc hc' hj, h.loop,h.sym j c,h₁,h₃,ct2 he hp] at A
  rw [ct3 hB hc hc' hj, h.loop,h.sym k c,h₂,h.sym k j,h₃,ct2 he hp] at D
  rw [ct3 hB hc hc' hj,h.sym p c,h.sym p j,h.sym p k] at X
  rw [ct3 hB hc hc' hj,h.sym q c,h.sym q j,h.sym q k] at Y
  have := h.nnr c p
  have := h.nnr c q
  have := h.nnr j q
  have := h.nnr k p
  rcases h.bit j p with hz|hz
  · exact ⟨c,k,j,hc',hc,hj.symm,by rw [hB,Finset.pair_comm j k],
      h₂,h₁,(h.sym k j).trans h₃,by omega,by omega⟩
  · exact ⟨c,j,k,hc,hc',hj,hB,h₁,h₂,h₃,hz,by omega⟩

theorem pickZ (j) (hj : j ∈ B) : ∃ z ∈ Z r, r j z = 1 := by
  have H := h.deg j
  rw [partition, mB j hj, h.sym j v, h.vb j hj] at H
  have hs := Finset.sum_sdiff (lr_sub (r := r)) (f := r j)
  rw [← hs] at H
  have hl := (h.count j (L r)).2
  rw [h.cardL] at hl
  have hc := h.bshape j hj
  have hb := (h.count j B).1
  have hp := (h.count j P).2
  rw [cardP] at hp
  apply h.pick
  unfold ct at hc hb hp hl ⊢
  unfold Z
  by_contra! hle
  have neq : ct r j B = 0 := by
    unfold ct
    dsimp only [V] at *
    omega
  obtain ⟨c,a,b,_,_,_,he,h₁,h₂,_⟩ := h.Bpath
  have ht : ∀ i ∈ B, r j i ≤ 0 := fun i hi =>
    (Finset.single_le_sum (f := r j) (fun _ _ => h.nnr _ _) hi).trans_eq neq
  rw [he] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · have := ht a (by simp [he]); omega
  · have := ht c (by simp [he]); rw [h.sym] at this; omega
  · have := ht c (by simp [he]); rw [h.sym] at this; omega

theorem layout : Nonempty (Site r) := by
  obtain ⟨t,t',ht,hT⟩ := two h.cardT
  have ta : t ∈ T r := by simp [hT]
  have tb : t' ∈ T r := by simp [hT]
  obtain ⟨htt,htu,_,htp,_⟩ := h.tshape t ta
  obtain ⟨_,htu',_,htp',_⟩ := h.tshape t' tb
  rw [ct2 hT ht, h.loop, zero_add] at htt
  obtain ⟨u,u',hu,hU,tu,tu'⟩ := h.matching ht ta tb h.cardU htu htu'
    (fun i hi => (h.ushape i hi).1)
  obtain ⟨p,q,hp,hP,tp,tq⟩ := h.matching ht (tr_sub ta) (tr_sub tb) cardP htp htp'
    (fun i hi => (h.Fcount i (Finset.mem_union_left _ hi)).2.2)
  have ua : u ∈ U r := by simp [hU]
  have ub : u' ∈ U r := by simp [hU]
  obtain ⟨l,l',hl,hL,ul,ul'⟩ := h.matching hu (ur_sub ua) (ur_sub ub) h.cardL
    (h.ushape u ua).2.2.2.2 (h.ushape u' ub).2.2.2.2
    (fun i hi => (h.Fcount i (Finset.mem_union_right _ hi)).2.2)
  obtain ⟨c,j,k,hc,hc',hj,hB,cj,ck,jk,jp,kq⟩ := h.label_b hp hP
  obtain ⟨z,hz,jz⟩ := h.pickZ j (by simp [hB])
  obtain ⟨n,hn,tn⟩ := h.pick (show 0 < ct r t (N r) by rw [h.rn t (tr_sub ta)]; decide)
  obtain ⟨n',hne,hN⟩ := two_of h.cardN hn
  exact ⟨⟨n,n',t,t',u,u',c,j,k,p,q,l,l',z,hne,hN,ht,hT,hu,hU,hc,hc',hj,hB,hp,hP,
      hl,hL,hz,(h.sym n t).trans tn,htt,cj,ck,jk,jz,tu,tu',tp,tq,ul,ul',jp,kq⟩⟩

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple
