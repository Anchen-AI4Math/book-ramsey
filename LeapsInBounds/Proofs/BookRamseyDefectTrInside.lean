module
public import LeapsInBounds.Proofs.BookRamseyDefectTrCuts
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
open LeapsInBounds.Proofs.IncidenceCuts
open Model
variable {r d : Mat} {k : Form} {t : Block}

namespace Frame
variable (h : Frame r d)
include h
theorem flip_sum (u v : Finset V) : (∑ i ∈ u, ct r i v) = ∑ j ∈ v, ct r j u := by
  unfold ct
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => h.sym _ _

theorem spare : (∑ z ∈ E, ct r z E) + (∑ z ∈ S, (ct r z E - (2 + ct r z P))) = 18 := by
  have he : (∑ z ∈ E, (ct r z E + ct r z P + ct r z S)) = ∑ _z ∈ E, (9 : ℤ) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have g := h.deg z
    rw [partition,valE z hz,sub_zero] at g
    exact g
  have hp : (∑ z ∈ P, (ct r z E + ct r z S)) = ∑ _z ∈ P, (7 : ℤ) :=
    Finset.sum_congr rfl fun z hz => (h.pivot hz).2.2
  rw [Finset.sum_sub_distrib,h.flip_sum S E]
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at he hp ⊢
  rw [h.flip_sum P E,h.flip_sum P S] at hp
  have h1 := cardE
  have h2 := cardP
  have h3 := cardS
  unfold card at *
  omega

theorem inside : (∑ z ∈ E, ct r z E) ≤ 18 := by
  have hs : (∑ z ∈ S, (2 + ct r z P)) ≤ ∑ z ∈ S, ct r z E := by
    refine Finset.sum_le_sum fun z hz => ?_
    have g := h.cost z
    rw [valS z hz,mul_one] at g
    exact g
  have g := h.spare
  rw [Finset.sum_sub_distrib] at g
  omega

theorem weighted_inside (i : V) (hi : i ∈ P) :
    (∑ z ∈ E, r i z * ct r z E) ≤ 7 + ct r i E := by
  have hp : (∑ x ∈ E, (dot r i x + 2*r i x)) ≤ ∑ _x ∈ E, (4 : ℤ) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have H := h.pair i x (fun e => Finset.disjoint_left.mp ep hx (e ▸ hi))
    have := h.nn i x
    have H0 : 0 ≤ common i x := Int.natCast_nonneg _
    omega
  have hdot : (∑ x ∈ E, dot r i x) = ∑ z, r i z * ct r z E := by
    unfold dot ct
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => congrArg (r i z * ·) (h.sym x z)
  have hs : 3 * ct r i S ≤ ∑ z ∈ S, r i z * ct r z E := by
    rw [ct,Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz' := h.cost z
    rw [valS z hz] at hz'
    have lb : r i z ≤ ct r z P := by
      rw [h.sym i z]
      exact Finset.single_le_sum (fun _ _ => h.nnr _ _) hi
    rcases h.bit i z with h0|h0 <;> rw [h0] <;> omega
  have hz : (∑ z ∈ P, r i z * ct r z E) = 0 := Finset.sum_eq_zero fun z hm => by
    rw [h.independent hi hm,zero_mul]
  rw [Finset.sum_add_distrib,hdot,partition,hz,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hp
  have := (h.pivot hi).2.2
  have h1 := cardE
  unfold card at h1
  change _ + 2 * ct r i E ≤ _ at hp
  omega
end Frame

structure Limited (k : Form) (t : Block) : Prop extends Model k t where
  total : (∑ x, ∑ y, t x y) ≤ 18
  weighted : ∀ i, (∑ x, contact k x i * ∑ y, t x y) ≤ 7 + ∑ x, contact k x i

theorem Layout.limited (s : Layout r k) (h : Frame r d) : Limited k s.block := by
  refine ⟨s.model h,?_,?_⟩
  · have g := h.inside
    unfold ct at g
    simp_rw [s.sumE] at g
    exact g
  · intro i
    have g := h.weighted_inside _ (s.pm i)
    unfold ct at g
    simp_rw [s.sumE,s.inc] at g
    exact g

theorem Limited.totalCut (h : Limited k t) {a}
    (bad : 18 < ∑ x, ∑ y, red a x y) : Cut (flags t) a 0 := by
  intro hs
  exact bad.not_ge ((Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => (h.toModel.bounds hs x y).1).trans h.total)

theorem Limited.weightCut (h : Limited k t) {a} (i : Pivot)
    (bad : 7 + (∑ x, contact k x i) < ∑ x, contact k x i * ∑ y, red a x y) :
    Cut (flags t) a 0 := by
  intro hs
  refine bad.not_ge (le_trans (Finset.sum_le_sum fun x _ => ?_) (h.weighted i))
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => (h.toModel.bounds hs x y).1)
    (by unfold contact edgeBit; split <;> omega)
#print axioms Layout.limited
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
