module
public import LeapsInBounds.Proofs.BookRamseyDefectPathLPCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator
local instance : NeZero p.n := ⟨by decide⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Dual
variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}
  {t : Choice}

def rejected (R : V → V → ℤ) (f : V → ℤ) :=
  outside.any fun i => decide (4 < (outside.map fun j => R i j * f j).sum + 2*f i)

def validBound (R : V → V → ℤ) (L : Terms) (e lo bit : ℤ) :=
  (List.range 8).all fun z => (options z).all fun x => (options z).all fun y =>
    if center x y z = 3-e ∧ (e = 0 ∨ line x y z v = bit) then
      decide (lo ≤ value (line x y z) L) || rejected R (line x y z)
    else true

def mark (t : Choice) (w : V) : ℤ := if w = t.2.1 ∨ w = t.2.2 then 1 else 0

variable {R : V → V → ℤ} (hr : Reduced a b t)
  (hR : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = R i j)
include hr hR

theorem accept {w : V} (hw : w ∈ E) (f : V → ℤ)
    (he : ∀ i ∈ outside, row b i w = f i) : rejected R f ≠ true := by
  intro bad
  obtain ⟨i,hi,hb⟩ := List.any_eq_true.mp bad
  have hn : i ≠ w := fun eq => by
    subst w
    exact (show ∀ i ∈ outside, i ∉ E by decide +kernel) i hi hw
  have hq := pair hr.1 i w hn
  have hu : (outside.map fun j => R i j * f j).sum ≤ ∑ j, row b i j * row b w j := by
    refine le_trans (b := ∑ j ∈ outside.toFinset, row b i j * row b w j) ?_ ?_
    · rw [List.sum_toFinset _ (show outside.Nodup by decide +kernel)]
      apply le_of_eq
      refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
      have hs : row b w j = row b j w := hr.1.hA.symm _ _
      rw [hR i hi j hj,hs,he _ hj]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro j _ _
      have hu : row b i j = 0 ∨ row b i j = 1 := hr.1.hA.binary _ _
      have hv : row b w j = 0 ∨ row b w j = 1 := hr.1.hA.binary _ _
      exact mul_nonneg (by omega) (by omega)
  have hd : 0 ≤ d b i w := deficit_nonnegative hr.1.hA _ _
  have bad' := of_decide_eq_true hb
  rw [he i hi] at hq
  omega

theorem refined (L : Terms) (lo extra bit : ℤ)
    (ok : legal L ∧ validBound R L 0 lo bit = true ∧
      (∀ w ∈ E, mark t w = 1 → val t.1 w = bit ∧ validBound R L 1 (lo+extra) bit = true) ∧
      bound t R L < ∑ w ∈ E, (lo + extra * mark t w)) : False := by
  have hx : (∑ w ∈ E, (lo + extra * mark t w)) ≤ ∑ w ∈ E, value (fun i => row b i w) L := by
    refine Finset.sum_le_sum fun w hw => ?_
    obtain ⟨x,y,z,hv,he⟩ := column hr w hw
    have heq : μ a b w = mark t w := hr.2.2 _
    rw [heq] at hv
    rw [agree he ok.1]
    have mh : mark t w = 0 ∨ mark t w = 1 := by unfold mark; split <;> simp
    have hh : validBound R L (mark t w) (lo + extra * mark t w) bit = true ∧
        (mark t w = 0 ∨ line x y z v = bit) := by
      rcases mh with h0|h1
      · simpa [h0] using ok.2.1
      · obtain ⟨hf,hh⟩ := ok.2.2.1 w hw h1
        refine ⟨by simpa only [h1,mul_one] using hh,Or.inr ?_⟩
        rw [← he v (by decide +kernel),hr.2.1,hf]
    obtain ⟨hu,hc⟩ := hh
    simp only [validBound,List.all_eq_true] at hu
    have hg := hu _ hv.1 _ hv.2.1 _ hv.2.2.1
    rw [if_pos ⟨hv.2.2.2,hc⟩] at hg
    exact of_decide_eq_true ((Bool.or_eq_true_iff.mp hg).resolve_right (accept hr hR hw _ he))
  exact ok.2.2.2.not_ge (hx.trans (upper hr hR ok.1))
#print axioms refined

end Dual
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
