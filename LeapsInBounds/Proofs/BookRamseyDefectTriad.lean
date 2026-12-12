module
public import LeapsInBounds.Proofs.BookRamseyDefectShapeClose
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

abbrev p : QModel := threeCases[5].model
abbrev V := Fin p.n
abbrev C := Fin p.m
abbrev Mat := V → V → ℤ
abbrev X : V := ⟨15,by decide⟩
abbrev Y : V := ⟨20,by decide⟩
abbrev Z : V := ⟨21,by decide⟩
def E : Finset V := bitmaskToFinset p.n 127
def P : Finset V := {X,Y,Z}
def S : Finset V := Finset.univ \ (E ∪ P)
def lab (z : V) := p.M.getD z.val 0
def mass (z : V) : ℤ := bitCountN p.m (lab z)
def common (x y : V) : ℤ := bitCountN p.m (lab x &&& lab y)
def hue (i : C) := S.filter fun z => (lab z).testBit i.val
def card (s : Finset V) : ℤ := s.card
def ct (r : Mat) (z : V) (s : Finset V) := ∑ i ∈ s, r z i
def dot (r : Mat) (z w : V) := ∑ i, r z i * r w i

theorem cardE : card E = 7 := by decide +kernel
theorem ep : Disjoint E P := by decide +kernel
theorem ps : Disjoint P S := by decide +kernel
theorem es : Disjoint E S := by decide +kernel
theorem valE : ∀ i ∈ E, mass i = 0 := by decide +kernel
theorem valP : ∀ i ∈ P, mass i = 2 := by decide +kernel
theorem valS : ∀ i ∈ S, mass i = 1 := by decide +kernel
theorem pivotMeet : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → common i j = 1 := by decide +kernel
theorem capOne : ∀ i ∈ P, ∀ k : C, p.hiCap (lab i) k.val = 1 := by decide +kernel
theorem cardS : card S = 12 := by decide +kernel
theorem cardP : card P = 3 := by decide +kernel

theorem partition (f : V → ℤ) :
    (∑ i, f i) = (∑ i ∈ E, f i) + (∑ i ∈ P, f i) + ∑ i ∈ S, f i := by
  have H := Finset.sum_sdiff (Finset.subset_univ (E ∪ P)) (f := f)
  rw [Finset.sum_union ep] at H
  unfold S
  omega

theorem channels (f : V → ℤ) : (∑ i ∈ S, f i) = ∑ k : C, ∑ i ∈ hue k, f i := by
  simp only [hue, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  have h : ∀ z ∈ S, ∃ k : C, (lab z).testBit k.val = true ∧
      ∀ u : C, (lab z).testBit u.val = true → u = k := by decide +kernel
  obtain ⟨k,hk,hu⟩ := h z hz
  rw [Finset.sum_eq_single k]
  · exact (if_pos hk).symm
  · intro i hi hn
    exact if_neg (fun he => hn (hu i he))
  · simp

theorem excess_sum (f : V → ℤ) :
    (∑ w, p.excess w * f w) = (∑ w ∈ P, f w) - ∑ w ∈ E, f w := by
  have H : ∀ w : V, p.excess w = (if w ∈ P then 1 else 0) - (if w ∈ E then 1 else 0) :=
    by decide +kernel
  simp_rw [H,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib]
  simp

variable {A : Fin 25 → Fin 25 → ℤ}
    {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
    {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem empty_lb (hr : RealizedQuot p A a b) (w : V) :
    2*mass w + (∑ z ∈ P, A (b w).1 (b z).1) ≤ ∑ z ∈ E, A (b w).1 (b z).1 := by
  have h := hr.adj_excess w
  rw [excess_sum (fun z => A (b w).1 (b z).1)] at h
  have eq : ∀ w : V, (∑ i : C, (p.hiCap (lab w) i.val : ℤ)) -
      (9 - bitCountN p.m (lab w)) = -(2 * mass w) := by decide +kernel
  unfold lab at eq
  rw [eq] at h
  omega

theorem deficit_empty (hr : RealizedQuot p A a b) (w : V) (hw : w ∈ P) :
    (∑ z ∈ E, deficit 2 9 A (b w).1 (b z).1) ≤ 1 + ∑ z ∈ P, deficit 2 9 A (b w).1 (b z).1 := by
  have hk : ∀ j, (∑ i, p.incK i j) ≤ 2 := by decide +kernel
  have h := hr.deficit_excess w hk
  have eq : ∀ w ∈ P, (∑ i, p.baseTheta w i) - p.rho w = -1 := by decide +kernel
  rw [eq w hw,excess_sum (fun z => deficit 2 9 A (b w).1 (b z).1)] at h
  omega


structure Frame (r d : Mat) : Prop where
  bit : ∀ i j, r i j = 0 ∨ r i j = 1
  sym : ∀ i j, r i j = r j i
  loop : ∀ i, r i i = 0
  nn : ∀ i j, 0 ≤ d i j
  dz : ∀ i, d i i = 0
  deg : ∀ i, (∑ j, r i j) = 9-mass i
  cost : ∀ i, 2*mass i + ct r i P ≤ ct r i E
  spent : ∀ i ∈ P, ct d i E ≤ 1 + ct d i P
  edge : ∀ i ∈ P, ∀ k, ct r i (hue k) ≤ 1
  pair : ∀ i j, i ≠ j → dot r i j + 2*r i j + d i j + common i j = 4

theorem actual (hr : RealizedQuot p A a b) :
    Frame (fun x y => A (b x).1 (b y).1) (fun x y => deficit 2 9 A (b x).1 (b y).1) := by
  refine ⟨fun _ _ => hr.hA.binary _ _,fun _ _ => hr.hA.symm _ _,fun _ => hr.hA.loopless _,
    fun _ _ => deficit_nonnegative hr.hA _ _,fun _ => deficit_diag hr.hA _,
    hr.highDegree,empty_lb hr,deficit_empty hr,?_,?_⟩
  · intro i hi k
    have h := (mixed_count_bounds hr k i).2
    have hc := capOne
    unfold lab at hc
    rw [hc i hi k, ← Finset.sum_filter] at h
    refine le_trans ?_ h
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by
      dsimp only
      rcases hr.hA.binary (b i).1 (b j).1 with h|h <;> omega)
    exact fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z,(Finset.mem_filter.mp hz).2⟩
  · intro i j hn
    have H := hr.highPair i j hn
    dsimp only [joint, dot,common,lab,V] at H ⊢
    omega

variable {r d : Mat} {i j : V}
namespace Frame
variable (h : Frame r d)
include h

theorem nnr (i j) : 0 ≤ r i j := by have := h.bit i j; omega

theorem in_cell (i j : V) (s : Finset V) :
    ct r i s + ct r j s ≤ card s + dot r i j := by
  have hc : (∑ k ∈ s, (r i k + r j k - 1)) ≤ dot r i j := by
    refine le_trans (Finset.sum_le_sum (g := fun k => r i k * r j k) ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun _ _ _ => mul_nonneg (h.nnr _ _) (h.nnr _ _)))
    intro k _
    rcases h.bit i k with a|a <;> rcases h.bit j k with b|b <;> rw [a,b] <;> decide
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  unfold card ct
  omega

theorem need (hi : i ∈ P) : 4 + ct r i P ≤ ct r i E := by
  have H := h.cost i
  rw [valP i hi] at H
  omega

theorem independent (hi : i ∈ P) (hj : j ∈ P) : r i j = 0 := by
  by_cases he : i = j
  · subst j; exact h.loop _
  have h₁ : r i j ≤ ct r i P := Finset.single_le_sum (fun _ _ => h.nnr _ _) hj
  have h₂ : r j i ≤ ct r j P := Finset.single_le_sum (fun _ _ => h.nnr _ _) hi
  rw [h.sym j i] at h₂
  have hp := h.pair i j he
  rw [pivotMeet i hi j hj he] at hp
  have hc := h.in_cell i j E
  rw [cardE] at hc
  have := h.need hi
  have := h.need hj
  have := h.nn i j
  have := h.bit i j
  omega

theorem pivot (hi : i ∈ P) :
    ct r i P = 0 ∧ 4 ≤ ct r i E ∧ ct r i E + ct r i S = 7 := by
  have hc : ct r i P = 0 := Finset.sum_eq_zero fun j hj => h.independent hi hj
  have hp := h.deg i
  rw [partition,valP i hi] at hp
  change ct r i E + ct r i P + ct r i S = _ at hp
  have := h.need hi
  omega

theorem meet (hi : i ∈ P) (hj : j ∈ P) (hn : i ≠ j) :
    ct r i E + ct r j E + d i j ≤ 10 := by
  have hp := h.pair i j hn
  rw [pivotMeet i hi j hj hn,h.independent hi hj] at hp
  have H := h.in_cell i j E
  rw [cardE] at H
  omega

end Frame

theorem pivotal_rows (hr : RealizedQuot p A a b) :
    ∀ i ∈ P, 4 ≤ (∑ z ∈ E, A (b i).1 (b z).1) ∧
      (∀ j ∈ P, A (b i).1 (b j).1 = 0) ∧
      (∀ k, (∑ z ∈ hue k, A (b i).1 (b z).1) ≤ 1) := by
  intro i hi
  have h := actual hr
  exact ⟨(h.pivot hi).2.1,fun _ hj => h.independent hi hj,h.edge i hi⟩

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
