module
public import LeapsInBounds.Proofs.BookRamseyDefectHue
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {r d : Mat}

variable {a b : Finset V} {x y z w v : V}

namespace Model
variable (h : Model r d)
include h

theorem two_shared (hz : z ∈ S) (hv : v ∈ S) (hne : z ≠ v)
    (hxz : r x z = 1) (hyz : r y z = 1) (hxv : r x v = 1) (hyv : r y v = 1) :
    2 ≤ dot r x y := by
  have H := lower (f := fun w => r x w * r y w)
    (fun _ => mul_nonneg (h.nnr _ _) (h.nnr _ _))
    (Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hv))
  rw [Finset.sum_insert (by simp [hne]),Finset.sum_singleton,hxz,hyz,hxv,hyv] at H
  exact H

/-- The transverse red edge x-z has already used its only common neighbour
in S. Thus x can only see the unique vertex missed by z in its opposite block. -/
theorem mirror (ha : Side a) (hb : Side b) (ht : Trans a b) (hx : x ∈ block r a)
    (hz : z ∈ block r b) (hw : w ∈ S) (hw' : w ∉ block r (flipSide b))
    (hxz : r x z = 1) (hxw : r x w = 1) (hzw : r z w = 1)
    (hv : ∀ k ∈ block r (flipSide b), r z k = 0 → k = v) : r x v = 1 := by
  have H := h.exactCross ha hb.flip (ht.other hb) hx
  obtain ⟨k,hk,hxk⟩ := h.pick (show 0 < ct r x (block r (flipSide b)) by omega)
  have he : r z k = 0 := by
    by_contra hn
    have := h.two_shared hw (member hk) (fun e => hw' (e.symm ▸ hk))
      hxw hzw hxk ((h.bit z k).resolve_left hn)
    have := h.unique ha hb ht hx hz hxz
    omega
  exact hv k hk he ▸ hxk

theorem no_triangle (ha : Side a) (hb : Side b) (ht : Trans a b) (hx : x ∈ block r a)
    (hw : w ∈ block r (flipSide a)) (hz : z ∈ block r b)
    (hxz : r x z = 1) (hzw : r z w = 1) : r x w = 0 := by
  by_contra hn
  have hxw := (h.bit x w).resolve_left hn
  obtain ⟨v,hv,_,hu⟩ := h.missing hb hz
  have hxv := h.mirror ha hb ht hx hz (member hw)
    (no_mem hw (trans_flip ha hb ht)) hxz hxw hzw hu
  have ht' := ((ht.rev ha hb).other ha).rev hb ha.flip
  have hwv := h.mirror ha.flip hb ht' hw hz (member hx)
    (no_mem hx ht.2) ((h.sym w z).trans hzw) ((h.sym w x).trans hxw)
    ((h.sym z x).trans hxz) hu
  have := h.two_shared (member hz) (member hv) (different hb hz hv)
    hxz ((h.sym w z).trans hzw) hxv hwv
  have := h.limit ha hx hw
  omega

theorem impossible : False := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by decide +kernel)
  let a := pin r x
  have ha : Side a := h.side hx
  have hx' : x ∈ block r a := own r hx
  obtain ⟨y,hy,_,hu⟩ := h.missing ha hx'
  have H := Finset.sum_le_sum (s := S)
    (f := fun z => r x z - if pin r z = flipSide a then r x z else 0)
    (g := fun z => r x z * r y z) (fun z hz => by
      by_cases he : pin r z = flipSide a
      · rw [if_pos he,sub_self]
        exact mul_nonneg (h.nnr _ _) (h.nnr _ _)
      rw [if_neg he,sub_zero]
      rcases h.bit x z with h0|h1
      · rw [h0,zero_mul]
      have hne : pin r z ≠ a := by
        intro hn
        have H : r x z ≤ ct r x (block r a) := Finset.single_le_sum
          (fun _ _ => h.nnr _ _) ((in_iff hz).mpr hn)
        rw [h.zero ha hx'] at H
        omega
      have ht : Trans (pin r z) a := ⟨hne,he⟩
      have hc := h.exactCross (h.side hz) ha.flip (ht.other ha) (own r hz)
      obtain ⟨w,hw,hzw⟩ := h.pick (show 0 < ct r z (block r (flipSide a)) by omega)
      have hw0 := h.no_triangle ha (h.side hz) (ht.rev (h.side hz) ha) hx' hw (own r hz) h1 hzw
      have hw' := hu w hw hw0
      rw [← hw',h.sym w z,hzw,mul_one])
  rw [Finset.sum_sub_distrib,← Finset.sum_filter] at H
  change ct r x S - ct r x (block r (flipSide a)) ≤ dot r x y at H
  rw [h.s x hx,h.opp2 ha hx'] at H
  have := h.limit ha hx' hy
  have := h.nnr x y
  omega

end Model

theorem exclude {A : Fin 25 → Fin 25 → ℤ}
    (a : Fin p.m ≃ {u // u ∈ lowVertices A})
    (b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot p A a b := by
  intro hr
  exact (actual hr).impossible

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
variable {A : Fin 25 → Fin 25 → ℤ}

def fourCases : List ThreeCase :=
  [threeCases[0],threeCases[4],threeCases[5],threeCases[6]]

theorem cover_111_four (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 111) :
    ∃ c ∈ fourCases, ∃ (a : Fin c.model.m ≃ {u // u ∈ lowVertices A})
      (b : Fin c.model.n ≃ {u // u ∈ Finset.univ \ lowVertices A}),
      RealizedQuot c.model A a b ∧ (rootLabels c.model).Pairwise (· < ·) := by
  obtain ⟨c,hc,a,b,hr,hs⟩ := cover_111_five h d edges
  refine ⟨c,?_,a,b,hr,hs⟩
  have hne : c ≠ threeCases[2] := by
    intro he
    subst c
    exact Singles.exclude a b hr
  simp only [fiveCases, fourCases, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  tauto

end LeapsInBounds.Proofs.BookRamseyDefectQuotient

