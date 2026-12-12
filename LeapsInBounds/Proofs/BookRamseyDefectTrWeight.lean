module
public import LeapsInBounds.Proofs.BookRamseyDefectTrHue
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


def bundle (r : Mat) (U : Finset V) (z : V) := ∑ x ∈ U, closed r x z

def weighted (r : Mat) (U : Finset V) (x y : V) (a b : ℤ) (z : V) :=
  bundle r U z + a * closed r x z + b * closed r y z

def cap (l m a b c e g q : ℤ) :=
  4*l*l+6*l-m-m*m + 2*a*(4*l-c) + 2*b*(4*l-e) + 9*a*a + 9*b*b +
  2*a*b*(4-g) - (2*q+1)*(10*l-2*m+9*a+9*b) + 22*(q*(q+1))

variable {r d : Mat}

namespace Frame
variable (h : Frame r d)
include h

theorem whole (U : Finset V) (hu : U ⊆ E ∪ P) :
    (∑ z, bundle r U z * bundle r U z) ≤ 4*card U*card U + 6*card U -
      (∑ i ∈ U, flagP i) - (∑ i ∈ U, flagP i)*(∑ i ∈ U, flagP i) ∧
    (∑ z, bundle r U z) = 10 * card U - 2 * ∑ i ∈ U, flagP i := by
  let f (z) := ∑ x ∈ U, closed r x z
  have sq : (∑ z, f z * f z) ≤
      4*card U*card U + 6*card U - (∑ i ∈ U, flagP i) -
        (∑ i ∈ U, flagP i)*(∑ i ∈ U, flagP i) := by
    have hupp := Finset.sum_le_sum (s := U) (fun i hi =>
      Finset.sum_le_sum (s := U) (fun j hj => h.pair_closed (hu hi) (hu hj)))
    have hd (i) (hi : i ∈ U) : (∑ j ∈ U, spike i j * (6-flagP i)) = 6-flagP i := by
      simp [spike,ite_mul,hi]
    have he : (∑ z, f z * f z) = ∑ i ∈ U, ∑ j ∈ U, ∑ z, closed r i z * closed r j z := by
      unfold f
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [he]
    refine hupp.trans (le_of_eq ?_)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [Finset.sum_congr rfl hd]
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,card]
    ring
  have deg : (∑ z, f z) = 10 * card U - 2 * ∑ i ∈ U, flagP i := by
    unfold f
    rw [Finset.sum_comm]
    simp_rw [h.sum_closed]
    rw [Finset.sum_sub_distrib,Finset.sum_congr rfl (fun i hi => flagMass i (hu hi))]
    simp [card,Finset.mul_sum,mul_comm]
  exact ⟨sq,deg⟩

theorem dot_single {x} (hx : x ∈ S) :
    (∑ z, closed r x z * closed r x z) = 9 := by
  have hh : dot r x x = 9 - mass x := by
    rw [← h.deg]
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases h.bit x z with hs|hs <;> rw [hs] <;> decide
  rw [h.dot_closed,hh,h.loop,valS x hx,spike,if_pos rfl]
  decide

theorem direct {i j} (hn : i ≠ j) :
    (∑ z, closed r i z * closed r j z) ≤ 4 - common i j := by
  rw [h.dot_closed,spike,if_neg hn]
  have := h.pair i j hn
  have := h.nn i j
  omega

theorem cross_single {U : Finset V} (hu : U ⊆ E ∪ P) {x} (hx : x ∈ S) :
    (∑ z, closed r x z * bundle r U z) ≤ 4 * card U - ∑ i ∈ U, common x i := by
  have hd (i) (hi : i ∈ U) : x ≠ i := by
    intro he
    subst i
    rcases Finset.mem_union.mp (hu hi) with hz|hz
    · exact Finset.disjoint_left.mp es hz hx
    · exact Finset.disjoint_left.mp ps hz hx
  have H := Finset.sum_le_sum fun i hi => h.direct (hd i hi)
  simp only [bundle,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine H.trans (le_of_eq ?_)
  simp [Finset.sum_sub_distrib,card,mul_comm]

set_option maxHeartbeats 1200000 in
theorem weighted_moment {U : Finset V} (hu : U ⊆ E ∪ P)
    {x y} (hx : x ∈ S) (hy : y ∈ S) (hn : x ≠ y) {a b : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℤ) :
    (∑ z, residual q (weighted r U x y a b z)) ≤
      cap (card U) (∑ i ∈ U, flagP i) a b (∑ i ∈ U, common x i)
        (∑ i ∈ U, common y i) (common x y) q := by
  let f := weighted r U x y a b
  have exp (z) : residual q (f z) =
      bundle r U z * bundle r U z +
      2*a*(closed r x z * bundle r U z) + 2*b*(closed r y z * bundle r U z) +
      a*a*(closed r x z * closed r x z) + b*b*(closed r y z * closed r y z) +
      2*a*b*(closed r x z * closed r y z) -
      (2*q+1)*(bundle r U z+a*closed r x z+b*closed r y z) + q*(q+1) := by
    unfold f weighted residual
    ring
  have ht := h.whole U hu
  have hs (v) (hv : v ∈ S) : (∑ z, closed r v z) = 9 := by
    rw [h.sum_closed,valS v hv];decide
  change (∑ z, residual q (f z)) ≤ _
  simp only [exp,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    h.dot_single hx,h.dot_single hy,hs x hx,hs y hy,ht.2]
  have h₁ := mul_le_mul_of_nonneg_left (h.cross_single hu hx) (show 0 ≤ 2*a by omega)
  have h₂ := mul_le_mul_of_nonneg_left (h.cross_single hu hy) (show 0 ≤ 2*b by omega)
  have h₃ := mul_le_mul_of_nonneg_left (h.direct hn) (mul_nonneg (show 0 ≤ 2*a by omega) hb)
  refine le_trans (add_le_add (sub_le_sub (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add ht.1 h₁) h₂) le_rfl) le_rfl) h₃) le_rfl) le_rfl) ?_
  unfold cap
  rw [show (p.n : ℤ) = 22 by decide +kernel]
  exact le_of_eq (by ring)

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
