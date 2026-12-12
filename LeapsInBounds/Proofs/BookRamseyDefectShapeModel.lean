module
public import LeapsInBounds.Proofs.BookRamseyDefectShapeLift
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


abbrev Block := Cell → Cell → ℤ
def inc (k : Kind) (x : Cell) (i : I) := bit (rep k x) i
def valency (k : Kind) (x : Cell) : ℤ := 8 - bitCountN 6 (rep k x).val
def limit (k : Kind) (x : Cell) (i : I) : ℤ :=
  4 - 2 * inc k x i - ∑ j, link i j * inc k x j

structure Model (k : Kind) (t : Block) : Prop where
  bit : ∀ i j, t i j = 0 ∨ t i j = 1
  loop : ∀ i, t i i = 0
  sym : ∀ i j, t i j = t j i
  row : ∀ x, (∑ y, t x y) = valency k x
  col : ∀ x i, (∑ y, t x y * inc k y i) ≤ limit k x i
  pair : ∀ x y, x ≠ y →
      2*t x y + (∑ z, t x z*t y z) + (∑ i, inc k x i*inc k y i) ≤ 4

variable {r : Mat} {k : Kind}

structure Layout (r : Mat) (k : Kind) where
  e : I ≃ {z // z ∈ E}
  f : Cell ≃ {z // z ∈ S}
  hits : ∀ x i, r (f x).1 (e i).1 = inc k x i
  ring : ∀ i j, r (e i).1 (e j).1 = link i j

theorem Frame.layout (h : Frame r) : ∃ k, Nonempty (Layout r k) := by
  obtain ⟨s⟩ := h.ring
  obtain ⟨c,hc⟩ := classified (s.counts h)
  obtain ⟨g,hg⟩ := LeapsInBounds.Proofs.LabelFiberTransport.exists_equiv_of_finset_fiber_counts
    Finset.univ S (assigned c) s.mask (s.equal h c hc)
  let v : Cell ≃ {i : Cell // i ∈ Finset.univ} :=
    ⟨fun i => ⟨i, Finset.mem_univ _⟩,fun i => i.1, fun _ => rfl, fun _ => rfl⟩
  have hi : Function.Injective (turn c) := fun i j => (turn_perm c i j).1
  let rot := Equiv.ofBijective (turn c) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  refine ⟨shape c, ⟨⟨rot.trans s.e, v.trans g,?_,?_⟩⟩⟩
  · intro x i
    change r (g (v x)).1 (s.atE (turn c i)) = _
    rw [← s.read h,hg (v x)]
    exact matrixTurn c x i
  · intro i j
    exact (s.matchLink h (turn c i) (turn c j)).trans (turn_perm c i j).2

namespace Layout
variable (s : Layout r k) (h : Frame r)

def row (x y) := r (s.f x).1 (s.f y).1

theorem sumE (u : V → ℤ) : (∑ z ∈ E, u z) = ∑ i, u (s.e i).1 := by
  rw [s.e.sum_comp (fun z => u z.1), ← Finset.sum_attach]; rfl

theorem sumS (u : V → ℤ) : (∑ z ∈ S, u z) = ∑ i, u (s.f i).1 := by
  rw [s.f.sum_comp (fun z => u z.1), ← Finset.sum_attach]; rfl

theorem eDeg (x) : ct r (s.f x).1 E = (bitCountN 6 (rep k x).val : ℤ) := by
  rw [ct,s.sumE,bitCountN_eq_sum,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [s.hits]
  simp [inc,bit]

include h

theorem feasible : Model k s.row := by
  refine ⟨fun _ _ => h.bit _ _, fun _ => h.loop _,fun _ _ => h.sym _ _,?_,?_,?_⟩
  · intro x
    have hp := (h.single (s.f x).2).2.2
    rw [s.eDeg,ct,s.sumS] at hp
    unfold row valency
    omega
  · intro x i
    have H := h.across (s.e i).2 (s.f x).2
    rw [jointOn,jointOn,s.sumE,s.sumS,h.sym _ (s.f x).1,s.hits] at H
    have hs (y) : r (s.e i).1 (s.f y).1 * r (s.f x).1 (s.f y).1 =
        s.row x y * inc k y i := by
      rw [h.sym _ (s.f y).1,s.hits,mul_comm]
      rfl
    simp_rw [s.ring,s.hits,hs] at H
    unfold limit
    omega
  · intro x y hn
    have H := h.pair (s.f x).1 (s.f y).1 (fun he => hn (s.f.injective (Subtype.ext he)))
    rw [jointOn,splitSum,h.sym (s.f x).1 T,h.tj (s.f x).2,zero_mul,s.sumE,s.sumS] at H
    simp_rw [s.hits] at H
    unfold row
    omega

end Layout
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor
