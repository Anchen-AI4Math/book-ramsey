module
public import LeapsInBounds.Proofs.BookRamseyDefectMoments
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

abbrev p : QModel := threeCases[4].model
abbrev V := Fin p.n
abbrev C := Fin p.m
abbrev Mat := V → V → ℤ
abbrev X : V := ⟨15,by decide⟩
abbrev Y : V := ⟨21,by decide⟩
def E : Finset V := bitmaskToFinset p.n 63
def P : Finset V := {X,Y}
def S : Finset V := Finset.univ \ (E ∪ P)
def lab (z : V) := p.M.getD z.val 0
def mass (z : V) : ℤ := bitCountN p.m (lab z)
def common (x y : V) : ℤ := bitCountN p.m (lab x &&& lab y)
def hue (i : C) := S.filter fun z => (lab z).testBit i.val
def card (s : Finset V) : ℤ := s.card
def ct (r : Mat) (z : V) (s : Finset V) := ∑ i ∈ s, r z i
def dot (r : Mat) (z w : V) := ∑ i, r z i * r w i

theorem cardE : card E = 6 := by decide +kernel
theorem ep : Disjoint E P := by decide +kernel
theorem ps : Disjoint P S := by decide +kernel
theorem es : Disjoint E S := by decide +kernel
theorem valE : ∀ i ∈ E, mass i = 0 := by decide +kernel
theorem valP : ∀ i ∈ P, mass i = 2 := by decide +kernel
theorem valS : ∀ i ∈ S, mass i = 1 := by decide +kernel
theorem valXY : common X Y = 1 := by decide +kernel
theorem xy : X ≠ Y := by decide
theorem inX : X ∈ P := by decide
theorem inY : Y ∈ P := by decide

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
    (∑ z ∈ E, deficit 2 9 A (b w).1 (b z).1) ≤ ∑ z ∈ P, deficit 2 9 A (b w).1 (b z).1 := by
  have hk : ∀ j, (∑ i, p.incK i j) ≤ 2 := by decide +kernel
  have h := hr.deficit_excess w hk
  have eq : ∀ w ∈ P, (∑ i, p.baseTheta w i) - p.rho w = 0 := by decide +kernel
  rw [eq w hw,excess_sum (fun z => deficit 2 9 A (b w).1 (b z).1)] at h
  omega


theorem pair_bound (hr : RealizedQuot p A a b) (v w : Fin p.n) (hp : v ∈ P) (hne : v ≠ w) :
    deficit 2 9 A (b v).1 (b w).1 + (∑ z ∈ E, A (b v).1 (b z).1) + (∑ z ∈ E, A (b w).1 (b z).1) ≤
      p.pairCap v w (A (b v).1 (b w).1) + 6 := by
  let j : Fin (rootCells p).length := ⟨0, by decide +kernel⟩
  have heq : bitmaskToFinset p.n ((rootCells p).getD j.val 0) = E := by decide +kernel
  have hl (u : Fin p.n) : ((highCounts (qm := p) b (rootCells p) u).getD j.val 0 : ℤ) =
      (∑ z ∈ E, A (b u).1 (b z).1) := by
    rw [highCounts_eq_sum hr, heq]
  have hc : bitCountN p.n ((rootCells p).getD j.val 0) = 6 := by decide +kernel
  have hv : cellHit (rootCells p) j v.val = false := (show ∀ i ∈ P, cellHit (rootCells p) j i.val = false by decide +kernel) v hp
  have h := (counts_deficit_interval hr hr.partition v w hne).2
  dsimp only [pairLower] at h
  have H := Finset.single_le_sum (f := fun i : Fin (rootCells p).length => max 0
      (shortened (rootCells p) i (highCounts (qm := p) b (rootCells p) v) w.val (A (b v).1 (b w).1) +
       shortened (rootCells p) i (highCounts (qm := p) b (rootCells p) w) v.val (A (b v).1 (b w).1) -
       room p.n (rootCells p) i v.val w.val))
    (fun _ _ => le_max_left _ _) (Finset.mem_univ j)
  have HP := (le_max_right _ _).trans H
  rw [shortened, shortened, room, hl v, hl w, hc, hv] at HP
  have := hr.hA.binary (b v).1 (b w).1
  cases hw : cellHit (rootCells p) j w.val <;> rw [hw] at HP <;> simp only
    [Bool.false_eq_true, ↓reduceIte] at HP <;> omega


structure Frame (r d : Mat) : Prop where
  bit : ∀ i j, r i j = 0 ∨ r i j = 1
  sym : ∀ i j, r i j = r j i
  loop : ∀ i, r i i = 0
  nn : ∀ i j, 0 ≤ d i j
  dz : ∀ i, d i i = 0
  deg : ∀ i, (∑ j, r i j) = 9-mass i
  cost : ∀ i, 2*mass i + ct r i P ≤ ct r i E
  spent : ∀ i ∈ P, ct d i E ≤ ct d i P
  edge : ∀ i ∈ P, ∀ k, ct r i (hue k) ≤ 1
  pair : ∀ i j, i ≠ j → dot r i j + 2*r i j + d i j + common i j = 4
  slot : ∀ i ∈ P, ∀ j, i ≠ j → d i j + ct r i E + ct r j E + 2*r i j + common i j ≤ 10

theorem actual (hr : RealizedQuot p A a b) :
    Frame (fun x y => A (b x).1 (b y).1) (fun x y => deficit 2 9 A (b x).1 (b y).1) := by
  refine ⟨fun _ _ => hr.hA.binary _ _,fun _ _ => hr.hA.symm _ _,fun _ => hr.hA.loopless _,
    fun _ _ => deficit_nonnegative hr.hA _ _,fun _ => deficit_diag hr.hA _,
    hr.highDegree,empty_lb hr,deficit_empty hr,?_,?_,?_⟩
  · intro i hi k
    have h := (mixed_count_bounds hr k i).2
    have hc : ∀ i ∈ P, ∀ k : C, p.hiCap (lab i) k.val = 1 := by decide +kernel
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
  · intro i hi j hn
    have H := pair_bound hr i j hi hn
    dsimp only [QModel.pairCap,ct,common,lab,V] at H ⊢
    omega

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Doubles
