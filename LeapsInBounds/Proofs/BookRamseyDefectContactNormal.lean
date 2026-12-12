module
public import LeapsInBounds.Proofs.BookRamseyDefectContactExterior
public import LeapsInBounds.Proofs.BookRamseyDefectContactCert
public import LeapsInBounds.Proofs.WeightedEdgeCover
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Forced
set_option maxHeartbeats 50000000
set_option maxRecDepth 16384


open WeightedEdgeCover


variable {A : Fin 25 → Fin 25 → ℤ}
  {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
  {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem product_count (f g : I → ℤ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) (hg : ∀ i, g i = 0 ∨ g i = 1) :
    ((Finset.univ.filter (fun i => f i = 1 ∧ g i = 1)).card : ℤ) =
      ∑ i, f i * g i := by
  rw [Finset.card_filter,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hf i with hi|hi <;> rcases hg i with hj|hj <;> simp [hi,hj]

theorem flag (b : Bool) : valZ b = 0 ∨ valZ b = 1 := by cases b <;> decide

theorem no_normal (s : ℕ) (hs : s ∈ [101012,108566,592022])
    (h : RealizedQuot p A a b)
    (hT : ∀ i : V, R b pivot i = valZ ((17987 : ℕ).testBit i.val))
    (hB : ∀ i : V, R b partner i = valZ (s.testBit i.val)) : False := by
  let F := fun i j : I => R b (ext i) (ext j)
  let adj := fun i j => decide (F i j = 1)
  have bin (i j : I) : F i j = 0 ∨ F i j = 1 := h.hA.binary _ _
  apply contradiction_of_realized s hs (adj := adj)
  refine ⟨?_,?_,fun _ => rfl,fun i => (fields s hs i).1,fun _ => Nat.zero_le _,?_,?_,?_⟩
  · intro i j
    have he : F i j = F j i := h.hA.symm _ _
    simp only [adj,he]
  · intro i
    have he : F i i = 0 := h.hA.loopless _
    simp [adj,he]
  · intro i
    have t := rowdeg h hT hB i
    have e := (fields s hs i).2.1
    have le := (fields s hs i).1
    rw [BookRamseyOneLow112.sum_filter_one_eq_card _ (F i) (fun j _ => bin i j)] at t
    simp only [adj,decide_eq_true_eq,cfg]
    apply Int.ofNat_inj.mp
    rw [t,Int.natCast_sub le,e]
    omega
  · intro i j
    have eq (z : Bool) : z = true ↔ valZ z = 1 := by cases z <;> decide
    have c := product_count (F i) (fun z => valZ ((full s z.val).testBit j.val))
      (bin i) (fun z => flag _)
    simp only [← eq] at c
    simp only [adj,decide_eq_true_eq,cfg]
    rw [c]
    exact mixedExt h hT hB hs i j
  · intro i j ne
    have he : valZ (adj i j) = F i j := by
      rcases bin i j with e|e <;> simp [adj,e,valZ]
    change ((Finset.univ.filter (fun z => adj i z = true ∧ adj j z = true)).card : ℤ) ≤
      4 - 2 * valZ (adj i j) - (bitCountN 5 (mask i.val &&& mask j.val) : ℤ) -
        valZ (tx i.val) * valZ (tx j.val) - valZ (bx s i.val) * valZ (bx s j.val)
    rw [he]
    simp only [adj,decide_eq_true_eq]
    rw [product_count (F i) (F j) (bin i) (bin j)]
    exact rowpair h hT hB i j ne

#print axioms no_normal

end Five.Forced
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
