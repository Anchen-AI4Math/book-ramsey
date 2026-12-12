module
public import LeapsInBounds.Proofs.BookRamseyDefectFrame

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple

variable {r d : Mat}

def R (r : Mat) := E.filter fun z => r v z = 1
def N (r : Mat) := E.filter fun z => r v z = 0
def L (r : Mat) := S.filter fun z => r v z = 1
def F (r : Mat) := P ∪ L r
def Z (r : Mat) := S \ L r

theorem cardE : card E = 6 := by decide +kernel
theorem cardB : card B = 3 := by decide +kernel
theorem cardP : card P = 2 := by decide +kernel
theorem cardS : card S = 10 := by decide +kernel
theorem mE : ∀ i ∈ E, m i = 0 := by decide +kernel
theorem mB : ∀ i ∈ B, m i = 1 := by decide +kernel
theorem mP : ∀ i ∈ P, m i = 2 := by decide +kernel
theorem mS : ∀ i ∈ S, m i = 1 := by decide +kernel
theorem mV : m v = 3 := by decide +kernel
theorem demE : ∀ i ∈ E, demand i = 0 := by decide +kernel
theorem demB : ∀ i ∈ B, demand i = 2 := by decide +kernel
theorem demS : ∀ i ∈ S, demand i = 1 := by decide +kernel
theorem EB : Disjoint E B := by decide +kernel
theorem EP : Disjoint E P := by decide +kernel
theorem ES : Disjoint E S := by decide +kernel
theorem PB : Disjoint P B := by decide +kernel
theorem SB : Disjoint S B := by decide +kernel
theorem PS : Disjoint P S := by decide +kernel
theorem vE : v ∉ E := by decide +kernel
theorem vB : v ∉ B := by decide +kernel
theorem vP : v ∉ P := by decide +kernel
theorem vS : v ∉ S := by decide +kernel

theorem nr_sub : N r ⊆ E := Finset.filter_subset _ _
theorem rr_sub : R r ⊆ E := Finset.filter_subset _ _
theorem lr_sub : L r ⊆ S := Finset.filter_subset _ _
theorem zr_sub : Z r ⊆ S := Finset.sdiff_subset
theorem PL : Disjoint P (L r) := PS.mono_right lr_sub
theorem EF : Disjoint E (F r) := Finset.disjoint_union_right.mpr ⟨EP, ES.mono_right lr_sub⟩

theorem sum_constZ (s : Finset V) (n : ℤ) : (∑ _i ∈ s, n) = card s * n := by
  rw [Finset.sum_const, nsmul_eq_mul]; rfl

theorem sum_of_eq {s : Finset V} {f : V → ℤ} {n : ℤ} (h : ∀ i ∈ s, f i = n) :
    (∑ i ∈ s, f i) = card s * n :=
  (Finset.sum_congr rfl h).trans (sum_constZ _ _)

theorem all_eq_of_sum {s : Finset V} {f : V → ℤ} {n : ℤ}
    (h : ∀ i ∈ s, f i ≤ n) (hs : (∑ i ∈ s, f i) = card s * n) :
    ∀ i ∈ s, f i = n := by
  intro i hi
  by_contra he
  have H := Finset.sum_lt_sum h ⟨i,hi,lt_of_le_of_ne (h i hi) he⟩
  rw [sum_constZ, hs] at H
  omega

theorem ct_union {X Y : Finset V} (hd : Disjoint X Y) (z : V) :
    ct r z (X ∪ Y) = ct r z X + ct r z Y := Finset.sum_union hd

namespace Frame
variable (h : Frame r d)
include h

theorem nnr (i j : V) : 0 ≤ r i j := by have := h.bit i j; omega
theorem le1 (i j : V) : r i j ≤ 1 := by have := h.bit i j; omega

theorem count (i : V) (s : Finset V) : 0 ≤ ct r i s ∧ ct r i s ≤ card s := by
  refine ⟨Finset.sum_nonneg fun _ _ => h.nnr _ _, ?_⟩
  have H := Finset.sum_le_sum (s := s) fun j _ => h.le1 i j
  simpa [ct, card] using H

theorem cardFilter (i : V) (s : Finset V) :
    card (s.filter (fun j => r i j = 1)) = ct r i s := by
  unfold card ct
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h.bit i j with he|he <;> simp [he]

theorem all_of_card {i : V} {s : Finset V} (he : ct r i s = card s) :
    ∀ j ∈ s, r i j = 1 :=
  all_eq_of_sum (fun j _ => h.le1 i j) (by rw [mul_one]; exact he)

theorem cut (s t : Finset V) :
    (∑ z ∈ s, ct r z t) = ∑ z ∈ t, ct r z s := by
  unfold ct
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h.sym _ _

theorem Eunion : E = R r ∪ N r := by
  ext z
  simp only [R, N, Finset.mem_union, Finset.mem_filter]
  have := h.bit v z
  tauto

theorem RN : Disjoint (R r) (N r) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  have := (Finset.mem_filter.mp hi).2
  have := (Finset.mem_filter.mp hj).2
  omega

theorem splitE (z : V) : ct r z E = ct r z (R r) + ct r z (N r) := by
  rw [h.Eunion, ct_union h.RN]

theorem cardR : card (R r) = 4 := (h.cardFilter v E).trans h.ve
theorem cardN : card (N r) = 2 := by
  have hc := congrArg card h.Eunion
  rw [cardE] at hc
  have h1 := h.cardR
  unfold card at hc h1 ⊢
  rw [Finset.card_union_of_disjoint h.RN] at hc
  omega

theorem vb : ∀ z ∈ B, r v z = 0 := by
  have H := h.balance v
  rw [h.ve, h.loop, if_neg (by decide +kernel)] at H
  intro z hz
  have hl : r v z ≤ ct r v B := Finset.single_le_sum (fun _ _ => h.nnr _ _) hz
  have := h.nnr v z
  omega

theorem cardL : card (L r) = 2 := by
  have H := h.deg v
  rw [partition, mV, h.loop, sum_of_eq h.vb, sum_of_eq h.vp] at H
  rw [L,h.cardFilter]
  have h0 := h.ve
  unfold ct at h0 ⊢
  simp only [mul_zero, add_zero] at H
  rw [h0] at H
  omega

theorem cardF : card (F r) = 4 := by
  have h1 := h.cardL
  have h2 := cardP
  unfold F
  unfold card at h1 h2 ⊢
  rw [Finset.card_union_of_disjoint PL]
  omega

theorem dotV (j : V) : dot r v j = ct r j (R r) + ct r j (L r) := by
  have step (s : Finset V) :
      (∑ i ∈ s, r v i * r j i) = ct r j (s.filter (fun i => r v i = 1)) := by
    rw [ct, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by rcases h.bit v i with he|he <;> simp [he]
  rw [dot, partition, step E, step S, h.loop,
    Finset.sum_eq_zero (s := B) (fun i hi => by rw [h.vb i hi, zero_mul]),
    Finset.sum_eq_zero (s := P) (fun i hi => by rw [h.vp i hi, zero_mul]), zero_mul]
  simp only [add_zero, R, L]

theorem Fcount : ∀ z ∈ F r, ct r z E = 3 ∧ ct r z (N r) = 2 ∧ ct r z (R r) = 1 := by
  intro z hz
  have hn := (h.count z (N r)).2
  rw [h.cardN] at hn
  have hl := (h.count z (L r)).1
  have hs := h.splitE z
  have hv := h.capV z (by
    intro he
    subst z
    rcases Finset.mem_union.mp hz with hp|hp
    · exact vP hp
    · exact vS (lr_sub hp))
  rw [h.dotV] at hv
  rcases Finset.mem_union.mp hz with hp|hp
  · rw [mP z hp, h.vp z hp, h.dv z hp] at hv
    have := h.pe z hp
    omega
  · have H := h.cost z
    have hr := (Finset.mem_filter.mp hp).2
    rw [h.sym z v, hr, demS z (lr_sub hp)] at H
    rw [hr, mS z (lr_sub hp)] at hv
    have := h.nn v z
    have := (h.count z P).1
    omega

theorem nF (z : V) (hz : z ∈ N r) : ∀ i ∈ F r, r z i = 1 := by
  intro i hi
  rw [h.sym]
  exact h.all_of_card ((h.Fcount i hi).2.1.trans h.cardN.symm) z hz

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple

