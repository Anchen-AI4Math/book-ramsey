module
public import LeapsInBounds.Proofs.BookRamseyDefectRim
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple

variable {r d : Mat}

theorem ct2 {s : Finset V} {a b : V} (he : s = {a,b}) (hn : a ≠ b) (i : V) :
    ct r i s = r i a + r i b := by
  rw [ct, he, Finset.sum_insert (by simp [hn]), Finset.sum_singleton]

theorem ct3 {s : Finset V} {a b c : V} (he : s = {a,b,c})
    (hn : a ≠ b) (hm : a ≠ c) (hk : b ≠ c) (i : V) :
    ct r i s = r i a + (r i b + r i c) := by
  rw [ct, he, Finset.sum_insert (by simp [hn,hm]), Finset.sum_insert (by simp [hk]), Finset.sum_singleton]

theorem two {s : Finset V} (hs : card s = 2) : ∃ a b, a ≠ b ∧ s = {a,b} :=
  Finset.card_eq_two.mp (by unfold card at hs; omega)

theorem two_of {s : Finset V} (hs : card s = 2) {a : V} (ha : a ∈ s) :
    ∃ b, a ≠ b ∧ s = {a,b} := by
  obtain ⟨i,j,hn,he⟩ := two hs
  rw [he] at ha ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨j,hn,rfl⟩
  · exact ⟨i,hn.symm,Finset.pair_comm ..⟩

theorem parts (h : Frame r d) (f : V → ℤ) :
    (∑ i, f i) = f v + (∑ i ∈ N r, f i) + (∑ i ∈ T r, f i) +
      (∑ i ∈ U r, f i) + (∑ i ∈ B, f i) + (∑ i ∈ P, f i) +
      (∑ i ∈ L r, f i) + (∑ i ∈ Z r, f i) := by
  rw [partition, h.Eunion, Finset.sum_union h.RN, h.Runion, Finset.sum_union TU]
  have H := Finset.sum_sdiff (lr_sub (r := r)) (f := f)
  unfold Z
  omega

namespace Frame
variable (h : Frame r d)
include h

theorem vr (i) (hi : i ∈ R r) : r i v = 1 :=
  (h.sym i v).trans (Finset.mem_filter.mp hi).2

theorem splitR (i) : ct r i (R r) = ct r i (T r) + ct r i (U r) := by
  rw [h.Runion, ct_union TU]

theorem rshape (i) (hi : i ∈ R r) :
    ct r i (R r) = 1 + ct r i P ∧ ct r i B = 2 - ct r i P ∧
    ct r i (L r) = 1 - ct r i P := by
  have := h.splitE i
  have := h.rn i hi
  have := h.re i hi
  have := h.r_identity i hi
  omega

theorem tshape (i) (hi : i ∈ T r) :
    ct r i (T r) = 1 ∧ ct r i (U r) = 1 ∧ ct r i B = 1 ∧ ct r i P = 1 ∧
      ct r i (L r) = 0 := by
  have ht (j) (hj : j ∈ T r) : ct r j (U r) + ct r j (T r) = 2 ∧
      ct r j B = 1 ∧ ct r j P = 1 ∧ ct r j (L r) = 0 ∧ 1 ≤ ct r j (U r) := by
    obtain ⟨k,hn,he⟩ := two_of h.cardT hj
    have hl : ct r j (T r) ≤ 1 := by rw [ct2 he hn, h.loop, zero_add]; exact h.le1 _ _
    have := h.rshape j (tr_sub hj)
    have := h.re j (tr_sub hj)
    have := h.splitR j
    have := (Finset.mem_filter.mp hj).2
    omega
  have hu (j) (hj : j ∈ U r) : ct r j (T r) ≤ 1 := by
    have := h.rshape j (ur_sub hj)
    have := h.re j (ur_sub hj)
    have := h.splitR j
    have := (h.count j (U r)).1
    have := (Finset.mem_filter.mp hj).2
    omega
  have hs := Finset.sum_le_sum (s := U r) hu
  rw [h.cut, sum_constZ, h.cardU] at hs
  have hs' := Finset.sum_le_sum (s := T r) (fun j hj => (ht j hj).2.2.2.2)
  rw [sum_constZ, h.cardT] at hs'
  have he := all_eq_of_sum hu (by rw [h.cut,h.cardU]; omega)
  have he' : ct r i (U r) = 1 := by
    by_contra hne
    have hh := Finset.sum_lt_sum (s := T r) (fun j hj => (ht j hj).2.2.2.2)
      ⟨i,hi,lt_of_le_of_ne (ht i hi).2.2.2.2 (Ne.symm hne)⟩
    rw [sum_constZ,h.cardT] at hh
    omega
  have := ht i hi
  omega

theorem ushape (i) (hi : i ∈ U r) :
    ct r i (T r) = 1 ∧ ct r i (U r) = 0 ∧ ct r i B = 2 ∧ ct r i P = 0 ∧
      ct r i (L r) = 1 := by
  have hu (j) (hj : j ∈ U r) : ct r j (T r) ≤ 1 := by
    have := h.rshape j (ur_sub hj)
    have := h.re j (ur_sub hj)
    have := h.splitR j
    have := (h.count j (U r)).1
    have := (Finset.mem_filter.mp hj).2
    omega
  have ht := all_eq_of_sum hu (by rw [h.cut, sum_of_eq (fun j hj => (h.tshape j hj).2.1),
    h.cardT,h.cardU]) i hi
  have := h.splitR i
  have := h.rshape i (ur_sub hi)
  have := h.re i (ur_sub hi)
  have := (Finset.mem_filter.mp hi).2
  omega

theorem bshape (i) (hi : i ∈ B) :
    ct r i E + ct r i B = 4 ∧ ct r i P + 2 ≤ ct r i E ∧ ct r i (U r) + ct r i (L r) ≤ 4 := by
  have hb := h.balance i
  have hcost := h.cost i
  rw [if_neg (not_or.mpr ⟨Finset.disjoint_right.mp EB hi, Finset.disjoint_right.mp SB hi⟩),
    h.sym i v, h.vb i hi] at hb
  rw [h.sym i v, h.vb i hi, demB i hi] at hcost
  have := (h.count i (U r)).2
  have := (h.count i (L r)).2
  have := h.cardU
  have := h.cardL
  omega

theorem Bpath : ∃ c j k, c ≠ j ∧ c ≠ k ∧ j ≠ k ∧ B = {c,j,k} ∧
    r c j = 1 ∧ r c k = 1 ∧ r j k = 0 := by
  have H := h.cut E B
  conv_lhs at H => rw [h.Eunion, Finset.sum_union h.RN, h.Runion, Finset.sum_union TU]
  rw [sum_of_eq (fun i hi => (h.tshape i hi).2.2.1),
      sum_of_eq (fun i hi => (h.ushape i hi).2.2.1),
      sum_of_eq (fun i hi => (h.ne i hi).2.2.2),h.cardN,h.cardT,h.cardU] at H
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp (show B.card = 3 by decide +kernel)
  rw [he, Finset.sum_insert (by simp [hab,hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton] at H
  have A := (h.bshape a (by simp [he])).1
  have B' := (h.bshape b (by simp [he])).1
  have C := (h.bshape c (by simp [he])).1
  rw [ct3 he hab hac hbc,h.loop] at A
  rw [ct3 he hab hac hbc,h.loop,h.sym b a] at B'
  rw [ct3 he hab hac hbc,h.loop,h.sym c a,h.sym c b] at C
  have := h.bit a b
  have := h.bit a c
  have := h.bit b c
  by_cases h0 : r b c = 0
  · exact ⟨a,b,c,hab,hac,hbc,he,by omega,by omega,h0⟩
  by_cases h1 : r a c = 0
  · exact ⟨b,a,c,hab.symm,hbc,hac,by rw [he, Finset.insert_comm],
      by rw [h.sym]; omega,by omega,h1⟩
  exact ⟨c,a,b,hac.symm,hbc.symm,hab,by rw [he]; ext; simp; tauto,
      by rw [h.sym]; omega,by rw [h.sym]; omega,by omega⟩

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple
