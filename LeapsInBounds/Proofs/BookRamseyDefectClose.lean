module
public import LeapsInBounds.Proofs.BookRamseyDefectPrefix
public import LeapsInBounds.Proofs.BookRamseyDefectSheet
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple

variable {r d : Mat}


open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted

namespace Site
variable (s : Site r) (h : Frame r d)
include h

theorem countR (i) : ct r i (R r) = r i s.t + r i s.t' + r i s.u + r i s.u' := by
  rw [h.splitR i, ct2 s.hT s.ht, ct2 s.hU s.hu]
  omega

theorem countE (i) : ct r i E = r s.n i + r s.n' i + r s.t i + r s.t' i + r s.u i + r s.u' i := by
  rw [h.splitE i, s.countR h i, ct2 s.hN s.hn, h.sym s.n i, h.sym s.n' i,
      h.sym s.t i, h.sym s.t' i, h.sym s.u i, h.sym s.u' i]
  omega

theorem countZ :
    r s.n s.z + r s.n' s.z + r s.t s.z + r s.t' s.z + r s.u s.z + r s.u' s.z +
      r s.c s.z + r s.j s.z + r s.j' s.z = 3 := by
  have H := h.balance s.z
  have hz := Finset.mem_sdiff.mp s.hz
  have hv : r v s.z = 0 := (h.bit v s.z).resolve_right
    (fun he => hz.2 (Finset.mem_filter.mpr ⟨hz.1,he⟩))
  rw [if_pos (Or.inr hz.1), h.sym s.z v, hv, s.countE h, ct3 s.hB s.hc s.hc' s.hj,
      h.sym s.z s.c, h.sym s.z s.j, h.sym s.z s.j'] at H
  omega

set_option maxHeartbeats 2500000 in
theorem constraints (hs : Strong r) : Sheet s.tab := by
  have hn : s.n ∈ N r := by simp [s.hN]
  have hn' : s.n' ∈ N r := by simp [s.hN]
  have ht : s.t ∈ T r := by simp [s.hT]
  have ht' : s.t' ∈ T r := by simp [s.hT]
  have hu : s.u ∈ U r := by simp [s.hU]
  have hu' : s.u' ∈ U r := by simp [s.hU]
  have hl : s.l ∈ L r := by simp [s.hL]
  have hl' : s.l' ∈ L r := by simp [s.hL]
  have hf : s.l ∈ F r := Finset.mem_union_right _ hl
  have hf' : s.l' ∈ F r := Finset.mem_union_right _ hl'
  have hp : s.p ∈ F r := Finset.mem_union_left _ (by simp [s.hP])
  have hp' : s.p' ∈ F r := Finset.mem_union_left _ (by simp [s.hP])
  constructor
  · exact h.bit s.n s.t'
  · exact h.bit s.n s.u
  · exact h.bit s.n s.u'
  · exact h.bit s.n s.c
  · exact h.bit s.n s.j
  · exact h.bit s.n s.j'
  · exact h.bit s.n' s.t
  · exact h.bit s.n' s.t'
  · exact h.bit s.n' s.u
  · exact h.bit s.n' s.u'
  · exact h.bit s.n' s.c
  · exact h.bit s.n' s.j
  · exact h.bit s.n' s.j'
  · exact h.bit s.t s.c
  · exact h.bit s.t s.j
  · exact h.bit s.t s.j'
  · exact h.bit s.t' s.c
  · exact h.bit s.t' s.j
  · exact h.bit s.t' s.j'
  · exact h.bit s.u s.c
  · exact h.bit s.u s.j
  · exact h.bit s.u s.j'
  · exact h.bit s.u' s.c
  · exact h.bit s.u' s.j
  · exact h.bit s.u' s.j'
  · exact h.bit s.c s.l
  · exact h.bit s.j s.l
  · exact h.bit s.j' s.l
  · exact h.bit s.c s.l'
  · exact h.bit s.j s.l'
  · exact h.bit s.j' s.l'
  · exact h.bit s.n s.z
  · exact h.bit s.n' s.z
  · exact h.bit s.t s.z
  · exact h.bit s.t' s.z
  · exact h.bit s.u s.z
  · exact h.bit s.u' s.z
  · exact h.bit s.c s.z
  · exact h.bit s.j' s.z
  · exact h.bit v s.j'
  · exact h.bit s.t' s.u
  · exact h.bit s.n s.n'
  · exact h.bit v s.c
  · exact h.bit v s.j
  · exact (Finset.mem_filter.mp (tr_sub ht)).2
  · exact (Finset.mem_filter.mp (tr_sub ht')).2
  · exact (Finset.mem_filter.mp (ur_sub hu)).2
  · exact (Finset.mem_filter.mp (ur_sub hu')).2
  · exact (Finset.mem_filter.mp (hl)).2
  · exact (Finset.mem_filter.mp (hl')).2
  · exact h.nF s.n hn s.p hp
  · exact h.nF s.n hn s.p' hp'
  · exact h.nF s.n hn s.l hf
  · exact h.nF s.n hn s.l' hf'
  · exact h.nF s.n' hn' s.p hp
  · exact h.nF s.n' hn' s.p' hp'
  · exact h.nF s.n' hn' s.l hf
  · exact h.nF s.n' hn' s.l' hf'
  · exact s.nt
  · exact s.tt
  · exact s.cj
  · exact s.cj'
  · exact s.jz
  · exact s.tu
  · exact s.tp
  · exact s.ul
  · exact s.jp
  · exact s.tu'
  · exact s.tp'
  · exact s.ul'
  · exact s.jp'
  · change r s.n s.t + r s.n s.t' + r s.n s.u + r s.n s.u' = 2
    rw [← s.countR h]
    exact (h.ne s.n hn).2.1
  · change r s.n s.c + r s.n s.j + r s.n s.j' = 1
    have H := (h.ne s.n hn).2.2.2
    rw [ct3 s.hB s.hc s.hc' s.hj] at H
    omega
  · change r s.n' s.t + r s.n' s.t' + r s.n' s.u + r s.n' s.u' = 2
    rw [← s.countR h]
    exact (h.ne s.n' hn').2.1
  · change r s.n' s.c + r s.n' s.j + r s.n' s.j' = 1
    have H := (h.ne s.n' hn').2.2.2
    rw [ct3 s.hB s.hc s.hc' s.hj] at H
    omega
  · change r s.n s.t + r s.n' s.t = 1
    have H := h.rn s.t (tr_sub ht)
    rw [ct2 s.hN s.hn,h.sym s.t s.n,h.sym s.t s.n'] at H
    exact H
  · change r s.n s.t' + r s.n' s.t' = 1
    have H := h.rn s.t' (tr_sub ht')
    rw [ct2 s.hN s.hn,h.sym s.t' s.n,h.sym s.t' s.n'] at H
    exact H
  · change r s.n s.u + r s.n' s.u = 1
    have H := h.rn s.u (ur_sub hu)
    rw [ct2 s.hN s.hn,h.sym s.u s.n,h.sym s.u s.n'] at H
    exact H
  · change r s.n s.u' + r s.n' s.u' = 1
    have H := h.rn s.u' (ur_sub hu')
    rw [ct2 s.hN s.hn,h.sym s.u' s.n,h.sym s.u' s.n'] at H
    exact H
  · change r s.t s.c + r s.t s.j + r s.t s.j' = 1
    have H := (h.tshape s.t ht).2.2.1
    rw [ct3 s.hB s.hc s.hc' s.hj] at H
    omega
  · change r s.t' s.c + r s.t' s.j + r s.t' s.j' = 1
    have H := (h.tshape s.t' ht').2.2.1
    rw [ct3 s.hB s.hc s.hc' s.hj] at H
    omega
  · change r s.u s.c + r s.u s.j + r s.u s.j' = 2
    have H := (h.ushape s.u hu).2.2.1
    rw [ct3 s.hB s.hc s.hc' s.hj] at H
    omega
  · change r s.u' s.c + r s.u' s.j + r s.u' s.j' = 2
    have H := (h.ushape s.u' hu').2.2.1
    rw [ct3 s.hB s.hc s.hc' s.hj] at H
    omega
  · change r s.n s.c + r s.n' s.c + r s.t s.c + r s.t' s.c + r s.u s.c + r s.u' s.c = 2
    have H := (h.bshape s.c (by simp [s.hB])).1
    rw [s.countE h,ct3 s.hB s.hc s.hc' s.hj,h.loop,s.cj,s.cj'] at H
    omega
  · change r s.n s.j + r s.n' s.j + r s.t s.j + r s.t' s.j + r s.u s.j + r s.u' s.j = 3
    have H := (h.bshape s.j (by simp [s.hB])).1
    rw [s.countE h,ct3 s.hB s.hc s.hc' s.hj,h.loop,h.sym s.j s.c,s.cj,s.jj] at H
    omega
  · change r s.n s.j' + r s.n' s.j' + r s.t s.j' + r s.t' s.j' + r s.u s.j' + r s.u' s.j' = 3
    have H := (h.bshape s.j' (by simp [s.hB])).1
    rw [s.countE h,ct3 s.hB s.hc s.hc' s.hj,h.loop,h.sym s.j' s.c,h.sym s.j' s.j,s.cj',s.jj] at H
    omega
  · change r s.c s.l + r s.j s.l + r s.j' s.l = 1
    have H := h.fb s.l hf
    rw [ct3 s.hB s.hc s.hc' s.hj,h.sym s.l s.c,h.sym s.l s.j,h.sym s.l s.j'] at H
    omega
  · change r s.c s.l' + r s.j s.l' + r s.j' s.l' = 1
    have H := h.fb s.l' hf'
    rw [ct3 s.hB s.hc s.hc' s.hj,h.sym s.l' s.c,h.sym s.l' s.j,h.sym s.l' s.j'] at H
    omega
  · change r s.n s.z + r s.n' s.z + r s.t s.z + r s.t' s.z + r s.u s.z + r s.u' s.z + r s.c s.z + r s.j s.z + r s.j' s.z = 3
    exact s.countZ h
  · exact s.charge4 h 4 9 [3,6,11] (by decide) (by decide)
  · exact s.charge4 h 6 13 [0,2,9] (by decide) (by decide)
  · exact s.charge3 h hs 7 8 [5,14] (by decide) (by decide) (by decide) (by decide)
  · exact s.charge4 h 6 13 [0,2,7] (by decide) (by decide)
  · exact s.charge3 h hs 8 10 [2,3] (by decide) (by decide) (by decide) (by decide)
  · exact s.charge4 h 2 8 [4,5,7,10,13] (by decide) (by decide)
  · exact s.charge4 h 6 13 [0,1,9] (by decide) (by decide)
  · exact s.charge3 h hs 0 9 [3,4,5,13] (by decide) (by decide) (by decide) (by decide)
  · exact s.charge4 h 5 12 [0,2,7] (by decide) (by decide)
  · exact s.charge3 h hs 9 11 [2,4] (by decide) (by decide) (by decide) (by decide)
  · exact s.charge4 h 2 8 [6,10,12] (by decide) (by decide)
  · exact s.charge4 h 6 13 [0,1,8] (by decide) (by decide)
  · exact s.charge4 h 2 9 [5,6,7,11,12] (by decide) (by decide)
  · exact s.charge4 h 5 12 [0,2,9] (by decide) (by decide)
  · exact s.charge4 h 6 7 [2,4,8,9,13] (by decide) (by decide)
  · exact s.charge4 h 4 5 [0,2,3,8,14] (by decide) (by decide)
  · exact s.charge4 h 6 13 [0,1,7] (by decide) (by decide)
  · exact s.charge4 h 5 12 [0,2,8] (by decide) (by decide)
  · exact s.charge3 h hs 8 10 [1,3] (by decide) (by decide) (by decide) (by decide)
  · exact s.charge4 h 2 7 [4,12,13] (by decide) (by decide)
  · exact s.charge4 h 2 8 [5,6,7,10,13] (by decide) (by decide)
  · exact s.charge4 h 5 7 [2,3,8,9,12] (by decide) (by decide)
  · exact s.charge4 h 6 13 [0,2,8] (by decide) (by decide)
  · exact s.charge4 h 1 2 [7,10,11,12,13] (by decide) (by decide)
  · exact s.charge4 h 2 9 [5,11,13] (by decide) (by decide)
  · exact s.charge4 h 2 6 [4,8,13] (by decide) (by decide)
  · exact s.charge4 h 3 5 [0,1,9] (by decide) (by decide)
  · exact s.charge4 h 4 6 [0,2,8] (by decide) (by decide)
  · exact s.charge4 h 1 5 [3,8,12] (by decide) (by decide)
  · exact s.charge4 h 2 6 [4,9,13] (by decide) (by decide)
  · exact s.charge4 h 3 8 [1,4,5,7,10] (by decide) (by decide)
  · exact s.charge3 h hs 0 7 [3,4,12,13] (by decide) (by decide) (by decide) (by decide)
  · exact s.charge4 h 2 8 [4,10,12] (by decide) (by decide)
  · exact s.charge3 h hs 9 11 [1,2] (by decide) (by decide) (by decide) (by decide)
  · exact s.charge4 h 6 7 [1,4,8,9,13] (by decide) (by decide)
  · exact s.charge4 h 1 9 [3,11,13] (by decide) (by decide)
  · exact s.charge4 h 1 7 [3,12,13] (by decide) (by decide)
  · exact s.charge4 h 4 9 [2,3,6,7,11] (by decide) (by decide)
  · exact s.charge3 h hs 9 11 [1,4] (by decide) (by decide) (by decide) (by decide)
  · exact s.charge4 h 1 9 [3,6,7,11,12] (by decide) (by decide)
  · exact s.charge4 h 1 4 [3,8,11] (by decide) (by decide)
  · exact s.charge4 h 1 8 [10,13,14] (by decide) (by decide)
  · exact s.charge4 h 1 8 [6,10,12] (by decide) (by decide)
  · exact s.charge3 h hs 0 8 [3,4,6,12] (by decide) (by decide) (by decide) (by decide)
  · exact s.charge4 h 5 9 [2,3,7,12,14] (by decide) (by decide)
  · exact s.charge4 h 6 8 [1,4,7,13,14] (by decide) (by decide)
  · exact s.charge4 h 2 8 [4,5,10,13,14] (by decide) (by decide)
  · exact s.charge4 h 3 8 [1,4,5,10,14] (by decide) (by decide)
  · exact s.charge4 h 4 9 [2,3,6,11,14] (by decide) (by decide)

end Site

theorem exclude {A : Fin 25 → Fin 25 → ℤ}
    (a : Fin p.m ≃ {u // u ∈ lowVertices A})
    (b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot p A a b := by
  intro hr
  have h := actual_frame hr
  obtain ⟨s⟩ := h.layout
  exact (s.constraints h (actual_strong hr)).obstruct

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple

namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
variable {A : Fin 25 → Fin 25 → ℤ}

def fiveCases : List ThreeCase :=
  [threeCases[0],threeCases[2],threeCases[4],threeCases[5],threeCases[6]]

theorem cover_111_five (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 111) :
    ∃ c ∈ fiveCases, ∃ (a : Fin c.model.m ≃ {u // u ∈ lowVertices A})
      (b : Fin c.model.n ≃ {u // u ∈ Finset.univ \ lowVertices A}),
      RealizedQuot c.model A a b ∧ (rootLabels c.model).Pairwise (· < ·) := by
  obtain ⟨c,hc,a,b,hr,hs⟩ := cover_111_six h d edges
  refine ⟨c,?_,a,b,hr,hs⟩
  have hne : c ≠ threeCases[1] := by
    intro he
    subst c
    exact PathTriple.exclude a b hr
  simp only [sixCases, fiveCases, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  tauto

end LeapsInBounds.Proofs.BookRamseyDefectQuotient

