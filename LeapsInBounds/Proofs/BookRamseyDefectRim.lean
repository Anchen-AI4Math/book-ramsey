module
public import LeapsInBounds.Proofs.BookRamseyDefectBorder
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple

variable {r d : Mat}

def T (r : Mat) := (R r).filter fun z => ct r z E = 3
def U (r : Mat) := (R r).filter fun z => ct r z E = 2
def J (r : Mat) := B.filter fun z => ct r z E = 3

theorem tr_sub : T r ⊆ R r := Finset.filter_subset _ _
theorem ur_sub : U r ⊆ R r := Finset.filter_subset _ _
theorem jb_sub : J r ⊆ B := Finset.filter_subset _ _

theorem TU : Disjoint (T r) (U r) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  have := (Finset.mem_filter.mp hi).2
  have := (Finset.mem_filter.mp hj).2
  omega

theorem BL : Disjoint B (L r) := SB.symm.mono_right lr_sub

theorem lower_subset {s : Finset V} (f : V → ℤ) (hn : ∀ i, 0 ≤ f i) :
    (∑ z ∈ s, f z) ≤ ∑ z, f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hn _)

namespace Frame
variable (h : Frame r d)
include h

theorem outside (z : V) (hz : z ∉ F r) : ct r z (N r) ≤ 1 := by
  rw [← h.cardFilter, card]
  have hle : ((N r).filter fun j => r z j = 1).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨hi,hzi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hzj⟩ := Finset.mem_filter.mp hj
    by_contra hn
    have he : (∑ t ∈ insert z (F r), r i t * r j t) = 5 := by
      rw [Finset.sum_insert hz, h.sym i z, h.sym j z, hzi, hzj,
        sum_of_eq (n := 1) (fun t ht => by rw [h.nF i hi t ht, h.nF j hj t ht, one_mul]),
        h.cardF]
      decide
    have hl : 5 ≤ dot r i j :=
      he.symm.le.trans (lower_subset _ (fun _ => mul_nonneg (h.nnr _ _) (h.nnr _ _)))
    have := h.cap i j hn
    have := h.nnr i j
    omega
  omega

theorem nIndependent (z : V) (hz : z ∈ N r) : ct r z (N r) = 0 := by
  unfold ct
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases hn : z = i
  · subst i; exact h.loop z
  have he : (∑ t ∈ F r, r z t * r i t) = 4 := by
    rw [sum_of_eq (n := 1) (fun t ht => by rw [h.nF z hz t ht, h.nF i hi t ht, one_mul]),
      h.cardF]
    decide
  have hl : 4 ≤ dot r z i :=
    he.symm.le.trans (lower_subset _ (fun _ => mul_nonneg (h.nnr _ _) (h.nnr _ _)))
  have := h.cap z i hn
  have := h.nnr z i
  omega

theorem ne (z : V) (hz : z ∈ N r) :
    ct r z E = 2 ∧ ct r z (R r) = 2 ∧ ct r z P = 2 ∧ ct r z B = 1 := by
  have hc := h.capV z (fun he => vE (he ▸ nr_sub hz))
  have hv := (Finset.mem_filter.mp hz).2
  have he := nr_sub hz
  have hl : ct r z (L r) = 2 := by
    rw [ct, sum_of_eq (n := 1) (fun i hi => h.nF z hz i (Finset.mem_union_right P hi)), h.cardL]
    decide
  have hp : ct r z P = 2 := by
    rw [ct, sum_of_eq (n := 1) (fun i hi => h.nF z hz i (Finset.mem_union_left _ hi)), cardP]
    decide
  rw [h.dotV, hl, h.de z he, hv, mE z he] at hc
  have hb := h.balance z
  rw [h.sym z v, hv, if_pos (Or.inl he)] at hb
  have hs := h.splitE z
  rw [h.nIndependent z hz] at hs
  omega

theorem rn (z : V) (hz : z ∈ R r) : ct r z (N r) = 1 := by
  apply all_eq_of_sum (s := R r) (f := fun i => ct r i (N r))
    (fun i hi => h.outside i (Finset.disjoint_left.mp EF (rr_sub hi))) _ z hz
  rw [h.cut, sum_of_eq (fun i hi => (h.ne i hi).2.1), h.cardN, h.cardR]
  decide

theorem r_identity (z : V) (hz : z ∈ R r) :
    ct r z E + ct r z (L r) = 3 ∧ ct r z (F r) ≤ 1 := by
  have he := rr_sub hz
  have hv := (Finset.mem_filter.mp hz).2
  have hc := h.capV z (fun hv => vE (hv ▸ he))
  rw [h.dotV, h.de z he, hv, mE z he] at hc
  have hcost := h.cost z
  rw [h.sym z v, hv, demE z he] at hcost
  have hs := h.splitE z
  rw [h.rn z hz] at hs
  rw [F, ct_union PL]
  omega

theorem rf (z : V) (hz : z ∈ R r) : ct r z (F r) = 1 := by
  apply all_eq_of_sum (s := R r) (f := fun i => ct r i (F r))
    (fun i hi => (h.r_identity i hi).2) _ z hz
  rw [h.cut, sum_of_eq (fun i hi => (h.Fcount i hi).2.2), h.cardF, h.cardR]

theorem re (z : V) (hz : z ∈ R r) :
    ct r z E = 2 + ct r z P ∧ (ct r z E = 2 ∨ ct r z E = 3) ∧ ct r z B = 4 - ct r z E := by
  have hc := (h.r_identity z hz).1
  have hf := h.rf z hz
  rw [F, ct_union PL] at hf
  have hb := h.balance z
  rw [h.sym z v, (Finset.mem_filter.mp hz).2, if_pos (Or.inl (rr_sub hz))] at hb
  have := (h.count z P).1
  have := (h.count z (L r)).1
  omega

theorem Runion : R r = T r ∪ U r := by
  ext z
  simp only [T,U,Finset.mem_union,Finset.mem_filter]
  exact ⟨fun hz => ((h.re z hz).2.1).elim (fun h2 => Or.inr ⟨hz,h2⟩)
    (fun h3 => Or.inl ⟨hz,h3⟩), fun H => H.elim And.left And.left⟩

theorem cardT : card (T r) = 2 := by
  have he : (∑ i ∈ R r, ct r i P) = 2 := by
    rw [h.cut, sum_of_eq (fun i hi => (h.Fcount i (Finset.mem_union_left _ hi)).2.2), cardP]
    decide
  rw [h.Runion, Finset.sum_union TU] at he
  have ht (i) (hi : i ∈ T r) : ct r i P = 1 := by
    have := (h.re i (tr_sub hi)).1
    have := (Finset.mem_filter.mp hi).2
    omega
  have hu (i) (hi : i ∈ U r) : ct r i P = 0 := by
    have := (h.re i (ur_sub hi)).1
    have := (Finset.mem_filter.mp hi).2
    omega
  rw [sum_of_eq ht, sum_of_eq hu] at he
  omega

theorem cardU : card (U r) = 2 := by
  have hm := h.cardR
  rw [h.Runion] at hm
  have ht := h.cardT
  unfold card at hm ht ⊢
  rw [Finset.card_union_of_disjoint TU] at hm
  omega

theorem Dtotal (z : V) (hz : z ∈ E) : ct d z E + ct d z B = 1 := by
  apply h.spare z hz
  rw [h.Eunion] at hz
  rcases Finset.mem_union.mp hz with hr|hn
  · rw [(h.re z hr).1, h.sym z v, (Finset.mem_filter.mp hr).2]
    omega
  · rw [(h.ne z hn).1, (h.ne z hn).2.2.1, h.sym z v, (Finset.mem_filter.mp hn).2]
    decide

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple

