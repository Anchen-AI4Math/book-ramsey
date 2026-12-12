module
public import LeapsInBounds.Proofs.BookRamseyDefectTripleAnchor
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


variable {r : Mat} {i j : V}

def H (r : Mat) := S.filter (fun z => ct r z E = 3)

theorem all_of_total {α : Type} {s : Finset α} {f g : α → ℤ}
    (le : ∀ i ∈ s, f i ≤ g i) (eq : (∑ i ∈ s, f i) = ∑ i ∈ s, g i) :
    ∀ i ∈ s, f i = g i := by
  intro i hi
  by_contra hn
  exact (Finset.sum_lt_sum le ⟨i,hi,lt_of_le_of_ne (le i hi) hn⟩).ne eq

def charge (r : Mat) (i j : V) := jointOn r i j E + jointOn r i j S + 2*r i j

namespace Frame
variable (h : Frame r)
include h

theorem transfer (s w : Finset V) :
    (∑ i ∈ s, ct r i w) = ∑ j ∈ w, ct r j s := by
  unfold ct
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => h.sym _ _

theorem hot_size : (H r).card = 6 := by
  have H₁ := h.transfer S E
  have H₂ : (∑ i ∈ E, ct r i S) = 36 := by
    rw [Finset.sum_congr rfl (fun i hi => (h.empty hi).2), Finset.sum_const,cardE]
    decide
  have H₃ : (∑ i ∈ S, ct r i E) = ∑ i ∈ S, ((2 : ℤ) + if ct r i E = 3 then 1 else 0) := by
    exact Finset.sum_congr rfl fun i hi => by have := h.single hi; split <;> omega
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,cardS,
    nsmul_eq_mul,nsmul_eq_mul] at H₃
  unfold H
  omega

theorem budget (hi : i ∈ E) (hj : j ∈ E) :
    charge r i j ≤ 3 + if i = j then 5 else 0 := by
  by_cases he : i = j
  · subst j
    have eq (s) : jointOn r i i s = ct r i s :=
      Finset.sum_congr rfl fun z _ => by rcases h.bit i z with a|a <;> rw [a] <;> decide
    rw [charge,h.loop,eq,eq,(h.empty hi).1,(h.empty hi).2,if_pos rfl]
    decide
  have hp := h.pair i j he
  rw [jointOn,splitSum,h.sym i T,h.sym j T,h.ti hi,h.ti hj] at hp
  rw [charge,if_neg he]
  unfold jointOn
  omega

theorem overlapSum (i : V) (w : Finset V) :
    (∑ j ∈ E, jointOn r i j w) = ∑ z ∈ w, r i z * ct r z E := by
  unfold jointOn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg (r i z * ·) (Finset.sum_congr rfl fun _ _ => h.sym _ _)

theorem bill (hi : i ∈ E) :
    (∑ j ∈ E, charge r i j) = 20 + ct r i (H r) := by
  have he : (∑ z ∈ E, r i z * ct r z E) = ct r i E * 2 := by
    rw [ct,Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz => by rw [(h.empty hz).1]
  have hs : (∑ z ∈ S, r i z * ct r z E) = ct r i S * 2 + ct r i (H r) := by
    unfold ct H
    rw [Finset.sum_mul,Finset.sum_filter,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have := h.single hz
    change r i z * ct r z E = r i z * 2 + if ct r z E = 3 then r i z else 0
    rcases h.bit i z with a|a <;> rw [a] <;> split <;> omega
  simp only [charge,Finset.sum_add_distrib]
  rw [h.overlapSum,h.overlapSum,he,hs,← Finset.mul_sum]
  change ct r i E * 2 + (ct r i S * 2 + ct r i (H r)) + 2*ct r i E = _
  rw [(h.empty hi).1,(h.empty hi).2]
  omega

theorem hot (hi : i ∈ E) : ct r i (H r) = 3 := by
  have hu (z) (hz : z ∈ E) : ct r z (H r) ≤ 3 := by
    have ht := Finset.sum_le_sum (s := E) (fun _ hw => h.budget hz hw)
    rw [h.bill hz, Finset.sum_add_distrib,Finset.sum_const,cardE,nsmul_eq_mul,
        Finset.sum_ite_eq,if_pos hz] at ht
    omega
  refine all_of_total hu ?_ i hi
  rw [h.transfer,Finset.sum_congr (s₁ := H r) rfl (fun z hz =>
    show ct r z E = 3 from (Finset.mem_filter.mp hz).2),Finset.sum_const,
    Finset.sum_const,h.hot_size,cardE]

theorem tight (hi : i ∈ E) (hj : j ∈ E) (hn : i ≠ j) :
    charge r i j = 3 := by
  have eq : (∑ z ∈ E, charge r i z) = ∑ z ∈ E, (3 + if i = z then 5 else 0) := by
    rw [h.bill hi,h.hot hi, Finset.sum_add_distrib,Finset.sum_const,cardE,nsmul_eq_mul,
        Finset.sum_ite_eq,if_pos hi]
    decide
  simpa [hn] using all_of_total (fun _ hw => h.budget hi hw) eq j hj

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor
