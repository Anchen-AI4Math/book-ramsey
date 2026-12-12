module
public import LeapsInBounds.Proofs.BookRamseyDefectSingles
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

variable {r d : Mat}

def Side (a : Finset V) := a ⊆ E ∧ card a = 2
def flipSide (a : Finset V) := E \ a
def block (r : Mat) (a : Finset V) := S.filter fun x => pin r x = a

variable {a b : Finset V} {x y : V}

theorem Side.flip (ha : Side a) : Side (flipSide a) := by
  refine ⟨Finset.sdiff_subset, ?_⟩
  have H := cardE
  have h₀ := ha.2
  unfold card at H h₀ ⊢
  rw [flipSide, Finset.card_sdiff_of_subset ha.1]
  omega

theorem Side.twice (ha : Side a) : flipSide (flipSide a) = a :=
  Finset.sdiff_sdiff_eq_self ha.1

theorem Side.ne (ha : Side a) : a ≠ flipSide a := by
  intro he
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < a.card by have := ha.2; unfold card at this; omega)
  exact (Finset.mem_sdiff.mp (show i ∈ flipSide a by rw [← he]; exact hi)).2 hi

theorem subset_eq (ha : Side a) (hb : Side b) (hs : a ⊆ b) : a = b :=
  Finset.eq_of_subset_of_card_le hs (by
    have := ha.2
    have := hb.2
    unfold card at *
    omega)

theorem member (hx : x ∈ block r a) : x ∈ S := (Finset.mem_filter.mp hx).1
theorem label (hx : x ∈ block r a) : pin r x = a := (Finset.mem_filter.mp hx).2
theorem own (r : Mat) (hx : x ∈ S) : x ∈ block r (pin r x) := Finset.mem_filter.mpr ⟨hx,rfl⟩

theorem meet (ha : Side a) (hb : Side b) : card (a ∩ b) =
    1 + (if a = b then 1 else 0 : ℤ) - (if a = flipSide b then 1 else 0 : ℤ) := by
  by_cases he : a = b
  · subst a; rw [Finset.inter_self,hb.2,if_pos rfl,if_neg hb.ne]; decide
  rw [if_neg he]
  by_cases hf : a = flipSide b
  · rw [if_pos hf,hf,show flipSide b ∩ b = ∅ by ext; simp [flipSide]]; decide
  rw [if_neg hf]
  have hl : (a ∩ b).card ≠ 0 := by
    intro hz
    exact hf (subset_eq ha hb.flip (fun i hi => Finset.mem_sdiff.mpr ⟨ha.1 hi,fun hh =>
      Finset.notMem_empty i ((Finset.card_eq_zero.mp hz) ▸ Finset.mem_inter.mpr ⟨hi,hh⟩)⟩))
  have hh : (a ∩ b).card < a.card := by
    by_contra! hz
    exact he (subset_eq ha hb ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left hz) ▸
      Finset.inter_subset_right))
  have := ha.2
  unfold card at *
  omega

theorem two (ha : Side a) : ∃ i j, i ≠ j ∧ a = {i,j} :=
  Finset.card_eq_two.mp (by have := ha.2; unfold card at this; omega)

theorem ct_pair {i j} (he : a = {i,j}) (hn : i ≠ j) (x : V) :
    ct r x a = r x i + r x j := by
  rw [ct,he, Finset.sum_insert (by simp [hn]), Finset.sum_singleton]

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

namespace Model
variable (h : Model r d)
include h

theorem nnr (i j) : 0 ≤ r i j := by have := h.bit i j; omega

theorem pick {s : Finset V} {i} (hc : 0 < ct r i s) : ∃ j ∈ s, r i j = 1 := by
  by_contra! H
  have he : ct r i s = 0 := Finset.sum_eq_zero fun j hj => (h.bit i j).resolve_right (H j hj)
  omega

theorem cardFilter (x : V) (a : Finset V) :
    card (a.filter (fun i => r x i = 1)) = ct r x a := by
  rw [card,ct,Finset.card_filter,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rcases h.bit x i with hx|hx <;> simp [hx]

theorem side (hx : x ∈ S) : Side (pin r x) :=
  ⟨Finset.filter_subset _ _,(h.cardFilter x E).trans (h.e x hx)⟩

theorem meet_pin (ha : Side a) (x) :
    card (pin r x ∩ a) = ct r x a := by
  rw [← h.cardFilter]
  have H : pin r x ∩ a = a.filter fun i => r x i = 1 := by
    ext i
    simp only [pin,Finset.mem_inter,Finset.mem_filter]
    exact ⟨fun ⟨⟨_,h₁⟩,h₂⟩ => ⟨h₂,h₁⟩,fun ⟨h₁,h₂⟩ => ⟨⟨ha.1 h₁,h₂⟩,h₁⟩⟩
  rw [H]

theorem eval (ha : Side a) (f : V → ℤ) :
    (∑ i ∈ a, ∑ x ∈ S, f x * r i x) =
      (∑ x ∈ S, f x) + (∑ x ∈ block r a, f x) - ∑ x ∈ block r (flipSide a), f x := by
  rw [Finset.sum_comm,block,block,Finset.sum_filter,Finset.sum_filter,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have H := meet (h.side hx) ha
  rw [h.meet_pin ha] at H
  rw [← Finset.mul_sum,Finset.sum_congr rfl (fun i _ => h.sym i x)]
  change f x * ct r x a = _
  rw [H,mul_sub,mul_add,mul_one,mul_ite,mul_ite,mul_one,mul_zero]

theorem sameCard (ha : Side a) : card (block r a) = card (block r (flipSide a)) := by
  have H := h.eval ha (fun _ => 1)
  simp only [one_mul] at H
  change (∑ i ∈ a, ct r i S) = _ at H
  rw [sum_of_eq (fun i hi => h.pop i (ha.1 hi)),ha.2,sum_constZ,sum_constZ,sum_constZ,cardS] at H
  omega

theorem sameColor (ha : Side a) (k : C) :
    (∑ x ∈ block r a, if color x = k then 1 else 0 : ℤ) =
      ∑ x ∈ block r (flipSide a), if color x = k then 1 else 0 := by
  have H := h.eval ha (fun x => if color x = k then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter] at H
  change (∑ i ∈ a, ct r i (hue k)) = _ at H
  rw [sum_of_eq (fun i hi => h.per i (ha.1 hi) k),ha.2,sum_constZ,show card (S.filter fun x => color x = k) = 6 from cardHue k] at H
  simp only [← Finset.sum_filter]
  omega

theorem count (ha : Side a) (hx : x ∈ S) :
    ct r x (block r a) + 2 * ct r x a = 2 + ct r x (block r (flipSide a)) := by
  have H := h.eval ha (r x)
  have W := Finset.sum_congr (s₁ := a) rfl (fun i hi => h.se x hx i (ha.1 hi))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_constZ,ha.2] at W
  have := h.s x hx
  unfold dot at W
  unfold ct at *
  omega

end Model
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Singles
