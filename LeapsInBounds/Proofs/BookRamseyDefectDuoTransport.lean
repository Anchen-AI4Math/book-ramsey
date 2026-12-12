module
public import LeapsInBounds.Proofs.BookRamseyDefectForced

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Duo

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

abbrev J (d : Five.Design) := Fin (rootCells d.model).length
private abbrev V := Fin 20
private abbrev Row := V → ℤ
private def label (d : Five.Design) (w : V) := d.model.M.getD w.val 0
private def C (d : Five.Design) (j : J d) :=
  bitmaskToFinset 20 ((rootCells d.model).getD j.val 0)
private def R (s : ℕ) (w : V) : ℤ := if s.testBit w.val then 1 else 0
private def total (d : Five.Design) (f : Row) (j : J d) := ∑ w ∈ C d j, f w
private def shared (d : Five.Design) (f g : Row) (j : J d) := ∑ w ∈ C d j, f w * g w

private def binary (f : Row) := ∀ w, f w = 0 ∨ f w = 1

private theorem binary_row (s : ℕ) : binary (R s) := by
  intro w; unfold R; split <;> simp

/-- One concrete count per cell. Use X &&& Y as input for intersections. -/
def bits (d : Five.Design) (X : ℕ) (j : J d) : ℤ :=
  bitCountN 20 (X &&& (rootCells d.model).getD j.val 0)

private theorem total_bits (d : Five.Design) (X : ℕ) (j : J d) :
    total d (R X) j = bits d X j := by
  unfold total C bitmaskToFinset bits
  rw [Finset.sum_filter, bitCountN_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_and]
  unfold R
  cases X.testBit i.val <;> cases ((rootCells d.model).getD j.val 0).testBit i.val <;> simp

private theorem shared_bits (d : Five.Design) (X Y : ℕ) (j : J d) :
    shared d (R X) (R Y) j = bits d (X &&& Y) j := by
  rw [← total_bits]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold R
  rw [Nat.testBit_and]
  cases X.testBit i.val <;> cases Y.testBit i.val <;> simp

/- The four possible colours have multiplicities determined by the
two row sums, their intersection, and the cardinality of the cell. -/
private def colour (d : Five.Design) (f g : Row) (w : V) :=
  (label d w, decide (f w = 1), decide (g w = 1))

private theorem four (d : Five.Design) (f g : Row) (hf : binary f) (hg : binary g) (j : J d) (u v : Bool) :
    ((Finset.univ.filter fun w => colour d f g w = (rootLabel d.model j,u,v)).card : ℤ) =
    if u then (if v then shared d f g j else total d f j - shared d f g j)
    else (if v then total d g j - shared d f g j else
      (C d j).card - total d f j - total d g j + shared d f g j) := by
  have eq : (Finset.univ.filter fun w => colour d f g w = (rootLabel d.model j,u,v)) =
      (C d j).filter fun w => decide (f w = 1) = u ∧ decide (g w = 1) = v := by
    ext w
    simp only [colour, label, C, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.mk.injEq, mem_bitmaskToFinset]
    exact and_congr_left' (eq_comm.trans (rootCells_hit d.model j w).symm)
  rw [eq, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, total, shared]
  cases u <;> cases v <;> simp only [Bool.false_eq_true, if_false, if_true]
  all_goals
    try rw [show ((C d j).card : ℤ) = ∑ _ ∈ C d j, (1 : ℤ) by simp]
    try simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases hf w with h|h <;> rcases hg w with k|k <;> norm_num [h,k]


variable {A : Fin 25 → Fin 25 → ℤ}
  {a : Fin 5 ≃ {u // u ∈ lowVertices A}}
  {b : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A}}
  {d : Five.Design}

def actual (d : Five.Design) (b : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A})
    (x : Fin 20) (j : J d) : ℤ :=
  (highCounts (qm := d.model) b (rootCells d.model) x).getD j.val 0

def overlap (d : Five.Design) (b : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A})
    (x y : Fin 20) (j : J d) : ℤ :=
  ∑ z ∈ bitmaskToFinset 20 ((rootCells d.model).getD j.val 0),
    A (b x).1 (b z).1 * A (b y).1 (b z).1

/-- Simultaneous transport of two singleton-labelled pivots. -/
theorem transport (h : RealizedQuot d.model A a b) (x y : Fin 20) (X Y : ℕ)
    (hx : ∀ w : Fin 20, d.model.M.getD w.val 0 = d.model.M.getD x.val 0 → w = x)
    (hy : ∀ w : Fin 20, d.model.M.getD w.val 0 = d.model.M.getD y.val 0 → w = y)
    (fx : ∀ j, bits d X j = actual d b x j)
    (fy : ∀ j, bits d Y j = actual d b y j)
    (both : ∀ j, bits d (X &&& Y) j = overlap d b x y j) :
    ∃ b' : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A}, RealizedQuot d.model A a b' ∧
      (∀ i, A (b' x).1 (b' i).1 = if X.testBit i.val then 1 else 0) ∧
      (∀ i, A (b' y).1 (b' i).1 = if Y.testBit i.val then 1 else 0) := by
  let f : Row := fun w => A (b x).1 (b w).1
  let g : Row := fun w => A (b y).1 (b w).1
  have hf : binary f := fun _ => h.hA.binary _ _
  have hg : binary g := fun _ => h.hA.binary _ _
  have F (j : J d) : total d (R X) j = total d f j := by
    rw [total_bits, fx]
    exact highCounts_eq_sum h _ _ _
  have G (j : J d) : total d (R Y) j = total d g j := by
    rw [total_bits, fy]
    exact highCounts_eq_sum h _ _ _
  have E (j : J d) : shared d (R X) (R Y) j = shared d f g j :=
    (shared_bits d X Y j).trans (both j)
  have eq (t : ℕ × Bool × Bool) :
      (Finset.univ.filter fun w => colour d (R X) (R Y) w = t).card =
      (Finset.univ.filter fun w => colour d f g w = t).card := by
    obtain ⟨m,u,v⟩ := t
    by_cases hm : ∃ w, label d w = m
    · obtain ⟨w,rfl⟩ := hm
      obtain ⟨j,hj,_⟩ := h.partition.2.2 w
      have hj' : rootLabel d.model j = label d w := (rootCells_hit d.model j w).mp hj
      apply Int.ofNat_inj.mp
      rw [← hj', four d (R X) (R Y) (binary_row _) (binary_row _), four d f g hf hg, F, G, E]
    · push Not at hm
      simp [colour, hm]
  obtain ⟨σ,hσ⟩ := LabelFiberTransport.exists_equiv_of_fiber_counts
    (colour d (R X) (R Y)) (colour d f g) eq
  have keep (w) : label d (σ w) = label d w := congrArg Prod.fst (hσ w)
  have hp := hx _ (keep x)
  have hb := hy _ (keep y)
  refine ⟨σ.trans b,⟨h.hm_bounds,h.hKlen,h.hMlen,h.hA,h.hdeg,h.hK_spec,?_⟩,?_,?_⟩
  · intro i w
    change A (a i).1 (b (σ w)).1 = _
    have hw := keep w
    unfold label at hw
    exact (h.hM_spec i (σ w)).trans (congrArg (fun m : ℕ => if m.testBit i.val then (1 : ℤ) else 0) hw)
  · intro w
    change A (b (σ x)).1 (b (σ w)).1 = R X w
    rw [hp]
    change f (σ w) = R X w
    have hw := congrArg (fun t => t.2.1) (hσ w)
    change decide (f (σ w) = 1) = decide (R X w = 1) at hw
    rcases hf (σ w) with e|e <;> rcases binary_row X w with r|r <;>
      simp [e,r] at hw ⊢
  · intro w
    change A (b (σ y)).1 (b (σ w)).1 = R Y w
    rw [hb]
    change g (σ w) = R Y w
    have hw := congrArg (fun t => t.2.2) (hσ w)
    change decide (g (σ w) = 1) = decide (R Y w = 1) at hw
    rcases hg (σ w) with e|e <;> rcases binary_row Y w with r|r <;>
      simp [e,r] at hw ⊢

/-- Endpoint-corrected cell intervals, with the residual high-pair budget. -/
theorem bounds_edge (h : RealizedQuot d.model A a b) (x y : Fin 20) (ne : x ≠ y)
    (e : ℤ) (edge : A (b x).1 (b y).1 = e) :
    (∀ j : J d,
      let u := actual d b x j - if cellHit (rootCells d.model) j y.val then e else 0
      let v := actual d b y j - if cellHit (rootCells d.model) j x.val then e else 0
      max 0 (u + v - room 20 (rootCells d.model) j x.val y.val) ≤ overlap d b x y j ∧
      overlap d b x y j ≤ min u v) ∧
    (∑ j, overlap d b x y j) ≤ d.model.pairCap x y e := by
  constructor
  · intro j
    have aux := cell_inter_bounds (C d j) x y ne
      (fun z => A (b x).1 (b z).1) (fun z => A (b y).1 (b z).1)
      (fun z => h.hA.binary _ _) (fun z => h.hA.binary _ _)
      (h.hA.loopless _) (h.hA.loopless _) (h.hA.symm _ _)
    simp only [C, mem_bitmaskToFinset, card_bitmaskToFinset, edge] at aux
    have row (v : Fin 20) : actual d b v j = ∑ z ∈ C d j, A (b v).1 (b z).1 :=
      highCounts_eq_sum h _ _ _
    dsimp only
    rw [row x, row y]
    exact aux
  · obtain ⟨hd,hc⟩ := low_high_disjoint_cover A
    have H := high_pair_deficit_formula h.hA hd hc
      (v := (b x).1) (w := (b y).1)
      (fun he => ne (b.injective (Subtype.ext he))) (high_deg_eq_9 h.hdeg b x)
      (high_deg_eq_9 h.hdeg b y)
    have hl : (∑ i ∈ lowVertices A, A i (b x).1 * A i (b y).1) =
        (bitCountN d.model.m (d.model.M.getD x.val 0 &&& d.model.M.getD y.val 0) : ℤ) := by
      rw [sum_over_L a, bitCountN_eq_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [h.hM_spec i x, h.hM_spec i y, Nat.testBit_and]
      cases (d.model.M.getD x.val 0).testBit i.val <;>
        cases (d.model.M.getD y.val 0).testBit i.val <;> simp
    rw [hl, sum_over_H b, edge] at H
    have sum : (∑ j, overlap d b x y j) =
        ∑ z : Fin 20, A (b x).1 (b z).1 * A (b y).1 (b z).1 :=
      partition_sum (q := d.model) h.partition (fun z => A (b x).1 (b z).1 * A (b y).1 (b z).1)
    rw [sum]
    have nn := deficit_nonnegative h.hA (b x).1 (b y).1
    rw [H] at nn
    exact sub_nonneg.mp nn

theorem bounds (h : RealizedQuot d.model A a b) (x y : Fin 20) (ne : x ≠ y)
    (blue : A (b x).1 (b y).1 = 0) :
    (∀ j : J d, max 0 (actual d b x j + actual d b y j - room 20 (rootCells d.model) j x.val y.val) ≤
      overlap d b x y j ∧ overlap d b x y j ≤ min (actual d b x j) (actual d b y j)) ∧
    (∑ j, overlap d b x y j) ≤ d.model.pairCap x y 0 := by
  simpa only [ite_self, sub_zero] using bounds_edge h x y ne 0 blue

#print axioms bounds_edge
#print axioms bounds
#print axioms transport
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Duo

