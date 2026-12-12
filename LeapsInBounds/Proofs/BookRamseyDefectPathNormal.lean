module
public import LeapsInBounds.Proofs.BookRamseyDefectPathBalance

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Canonical high row masks, ordered by the attachment receiving
the one unit of available centre capacity (none, 1, 3, 5). -/
def masks : List ℕ := [99847,99971,107015,558599]
def bit (s : ℕ) (x : V) := s.testBit x.val
def val (s : ℕ) (x : V) : ℤ := if bit s x then 1 else 0
def cost (s : ℕ) : ℤ := if s = 99847 then 1 else 0

theorem masks_checked :
    [(cost 99847, tally (val 99847)), (cost 99971, tally (val 99971)),
     (cost 107015, tally (val 107015)), (cost 558599, tally (val 558599))] =
    [(1,[3,0,2,0,2,0,0]), (0,[2,1,2,0,2,0,0]),
     (0,[3,0,1,1,2,0,0]), (0,[3,0,2,0,1,1,0])] := by decide +kernel

private theorem all_cells (f g : V → ℤ) (he : tally f = tally g) :
    ∀ i, ct f i = ct g i := by
  simp only [tally, List.cons.injEq, and_true] at he
  intro i
  by_cases hi : 6 < i
  · have hb : ∀ x : V, label x ≤ 6 := by decide +kernel
    have ht : Refine.fibre label i = ∅ := by
      ext x
      simp [Refine.fibre, ne_of_lt ((hb x).trans_lt hi)]
    simp [ct, ht]
  · have hh : i ≤ 6 := by omega
    interval_cases i <;> tauto

private theorem degrees (f : V → ℤ) (g : V → Bool)
    (hf : ∀ w, f w = if g w then 1 else 0) (i) :
    (Refine.degree label g i : ℤ) = ct f i := by
  simp only [Refine.degree, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, ct, hf]

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem relabel (h : RealizedQuot p A a b) (σ : Equiv.Perm V)
    (hs : ∀ w, label (σ w) = label w) : RealizedQuot p A a (σ.trans b) := by
  refine ⟨h.hm_bounds,h.hKlen,h.hMlen,h.hA,h.hdeg,h.hK_spec,?_⟩
  intro i w
  change A (a i).1 (b (σ w)).1 = _
  have hw := hs w
  unfold label at hw
  rw [h.hM_spec, hw]

theorem fix_v (σ : Equiv.Perm V) (hs : ∀ w, label (σ w) = label w) : σ v = v :=
  (show ∀ w, label w = label v → w = v by decide +kernel) _ (hs v)

theorem normalize (h : RealizedQuot p A a b) :
    ∃ (b' : V ≃ {u // u ∈ Finset.univ \ lowVertices A}) (s : ℕ),
      s ∈ masks ∧ RealizedQuot p A a b' ∧ row b' v = val s ∧ μ a b' v = cost s := by
  have hh := pivot_rows h
  rw [← masks_checked] at hh
  have hc : ∃ s ∈ masks, μ a b v = cost s ∧ tally (row b v) = tally (val s) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hh
    rcases hh with e|e|e|e
    · exact ⟨99847,by decide,e⟩
    · exact ⟨99971,by decide,e⟩
    · exact ⟨107015,by decide,e⟩
    · exact ⟨558599,by decide,e⟩
  obtain ⟨s,hs,he,ht⟩ := hc
  let f := fun w => decide (row b v w = 1)
  have hf (w) : row b v w = if f w then 1 else 0 := by
    have : row b v w = 0 ∨ row b v w = 1 := h.hA.binary _ _
    rcases this with e|e <;> simp [f,e]
  have hd (i) : Refine.degree label (bit s) i = Refine.degree label f i := by
    apply Int.ofNat_inj.mp
    rw [degrees (val s) _ (fun _ => rfl), degrees _ _ hf, all_cells _ _ ht]
  obtain ⟨σ,hσ,H⟩ := Refine.recolor label f (bit s) hd
  have hv := fix_v σ hσ
  refine ⟨σ.trans b,s,hs,relabel h σ hσ,?_,?_⟩
  · funext w
    change row b (σ v) (σ w) = _
    rw [hv,hf,H]; rfl
  · change μ a b (σ v) = _
    rw [hv,he]

#print axioms normalize
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
