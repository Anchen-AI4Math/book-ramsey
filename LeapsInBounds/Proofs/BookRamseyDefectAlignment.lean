module
public import LeapsInBounds.Proofs.BookRamseyDefectAnchorRows
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


variable {r d : Mat} {x y z : V}

theorem cardA (h : Frame r d) (hx : x ∈ P) : (A0 r x).card = 4 := by
  have h₁ := h.cardFilter x E
  rw [h.pin4 hx] at h₁
  change card (A0 r x) = _ at h₁
  unfold card at h₁
  omega

def flags (r : Mat) (z : V) : Bool × Bool := (decide (r X z = 1),decide (r Y z = 1))

def patternE (triple : Bool) (i : Fin 6) : Bool × Bool :=
  (decide (i.val < 4), if triple then decide (1 ≤ i.val ∧ i.val < 5) else decide (2 ≤ i.val))

theorem histE : ∀ b : Bool, ∀ t : Bool × Bool,
    (Finset.univ.filter (fun i => patternE b i = t)).card =
      (if t.1 = t.2 then if t.1 then (if b then 3 else 2) else (if b then 1 else 0)
       else if b then 1 else 2) := by decide +kernel

namespace Frame
variable (h : Frame r d)
include h

theorem inter : ((A0 r X ∩ A0 r Y).card : ℤ) + d X Y = 3 := by
  have H := h.pair X Y xy
  rw [valXY,h.xbounds.1,dot,partition] at H
  have hp : (∑ i ∈ P, r X i * r Y i) = 0 := by
    rw [P,Finset.sum_insert (by decide),Finset.sum_singleton,h.loop,h.loop,zero_mul,mul_zero,add_zero]
  have hs : (∑ i ∈ S, r X i * r Y i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases h.bit X i with a|a
    · rw [a,zero_mul]
    rcases h.bit Y i with b|b
    · rw [b,mul_zero]
    exact False.elim (Finset.disjoint_left.mp h.disjointF
      (Finset.mem_filter.mpr ⟨hi,a⟩) (Finset.mem_filter.mpr ⟨hi,b⟩))
  have he : (∑ i ∈ E, r X i * r Y i) = ((A0 r X ∩ A0 r Y).card : ℤ) := by
    have hi : A0 r X ∩ A0 r Y = E.filter (fun i => r X i = 1 ∧ r Y i = 1) := by
      ext
      simp [A0]
      tauto
    rw [hi,Finset.card_filter,Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h.bit X i with a|a <;> rcases h.bit Y i with b|b <;> simp [a,b]
  rw [hp,hs,he] at H
  omega

theorem splitE :
    ∃ b : Bool, (A0 r X ∩ A0 r Y).card = (if b then 3 else 2) ∧
      ∀ t, (Finset.univ.filter (fun i => patternE b i = t)).card =
        (E.filter (fun z => flags r z = t)).card := by
  have h₁ := cardA h inX
  have h₂ := cardA h inY
  have hi := h.inter
  have hn := h.nn X Y
  have hu : A0 r X ∪ A0 r Y ⊆ E :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h₃ := Finset.card_le_card hu
  have h₄ := Finset.card_union_add_card_inter (A0 r X) (A0 r Y)
  have he : E.card = 6 := by decide +kernel
  let b := decide ((A0 r X ∩ A0 r Y).card = 3)
  have h₅ : (A0 r X ∩ A0 r Y).card = (if b then 3 else 2) := by
    simp only [b,decide_eq_true_eq]
    split <;> omega
  refine ⟨b,h₅,?_⟩
  intro t
  rw [histE]
  rcases t with ⟨_|_,_|_⟩
  · have hz : E.filter (fun z => flags r z = (false,false)) = E \ (A0 r X ∪ A0 r Y) := by
      ext
      simp [flags,A0]
      tauto
    rw [hz,Finset.card_sdiff_of_subset hu]
    cases hb : b <;> rw [hb] at h₅ <;> simp at h₅ ⊢ <;> omega
  · have hz : E.filter (fun z => flags r z = (false,true)) = A0 r Y \ A0 r X := by
      ext
      simp [flags,A0]
      tauto
    rw [hz,Finset.card_sdiff]
    cases hb : b <;> rw [hb] at h₅ <;> simp at h₅ ⊢ <;> omega
  · have hz : E.filter (fun z => flags r z = (true,false)) = A0 r X \ A0 r Y := by
      ext
      simp [flags,A0]
      tauto
    rw [hz,Finset.card_sdiff, Finset.inter_comm]
    cases hb : b <;> rw [hb] at h₅ <;> simp at h₅ ⊢ <;> omega
  · have hz : E.filter (fun z => flags r z = (true,true)) = A0 r X ∩ A0 r Y := by
      ext
      simp [flags,A0]
      tauto
    rw [hz]
    exact h₅.symm

theorem layoutE :
    ∃ (b : Bool) (e : Fin 6 ≃ {z // z ∈ E}),
      (A0 r X ∩ A0 r Y).card = (if b then 3 else 2) ∧
      ∀ i, flags r (e i).1 = patternE b i := by
  obtain ⟨b,hb,H⟩ := h.splitE
  obtain ⟨e,he⟩ := LeapsInBounds.Proofs.LabelFiberTransport.exists_equiv_of_finset_fiber_counts
    Finset.univ E (patternE b) (flags r) H
  exact ⟨b, (show Fin 6 ≃ {i : Fin 6 // i ∈ Finset.univ} from
    ⟨fun i => ⟨i, Finset.mem_univ _⟩,fun i => i.1, fun _ => rfl, fun _ => rfl⟩).trans e, hb, fun i => he ⟨i,Finset.mem_univ _⟩⟩

def col (z : V) : C := if lab z = 1 then ⟨0, by decide⟩ else if lab z = 2 then ⟨1, by decide⟩ else ⟨2, by decide⟩

theorem layoutF (hx : x ∈ P) :
    ∃ e : C ≃ {z // z ∈ F r x}, ∀ i, lab (e i).1 = 2^i.val := by
  have H (k : C) : (Finset.univ.filter (fun i : C => i = k)).card =
      ((F r x).filter (fun i => col i = k)).card := by
    have ht : ∀ k : C, ∀ i ∈ S, col i = k ↔ (lab i).testBit k.val = true :=
      by decide +kernel
    have he : ((F r x).filter (fun i => col i = k)) = (hue k).filter fun i => r x i = 1 := by
      ext i
      simp only [F,hue,Finset.mem_filter]
      exact ⟨fun ⟨⟨hi,hr⟩,hk⟩ => ⟨⟨hi,(ht k i hi).mp hk⟩,hr⟩,
        fun ⟨⟨hi,hk⟩,hr⟩ => ⟨⟨hi,hr⟩,(ht k i hi).mpr hk⟩⟩
    have H := h.cardFilter x (hue k)
    rw [h.hue1 hx k] at H
    unfold card at H
    have ht' : ∀ k : C, (Finset.univ.filter (fun i : C => i = k)).card = 1 := by decide +kernel
    rw [he,ht' k]
    omega
  obtain ⟨e,he⟩ := LeapsInBounds.Proofs.LabelFiberTransport.exists_equiv_of_finset_fiber_counts
    Finset.univ (F r x) (fun i : C => i) col H
  let q : C ≃ {i : C // i ∈ Finset.univ} :=
    ⟨fun i => ⟨i, Finset.mem_univ _⟩,fun i => i.1, fun _ => rfl, fun _ => rfl⟩
  refine ⟨q.trans e, fun i => ?_⟩
  have hy : ∀ i ∈ S, lab i = 2^(col i).val := by decide +kernel
  exact (hy _ (Finset.mem_filter.mp (e (q i)).2).1).trans
    (congrArg (fun k : C => (2 : ℕ)^k.val) (he (q i)))

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles
