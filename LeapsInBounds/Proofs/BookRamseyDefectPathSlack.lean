module
public import LeapsInBounds.Proofs.BookRamseyDefectPathColumns

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

local instance : NeZero p.n := ⟨by decide⟩

abbrev Arc := V × V
abbrev Line := V × Bool

def arcs (s : List V) : List Arc := s.flatMap fun i => s.map (i, ·)

def charge (D : V → V → ℤ) (s : List Arc) := (s.map fun e => D e.1 e.2).sum

def slack (t : Choice) (R : V → V → ℤ) (s : List V) : ℤ :=
  let z := (s.map (e15 t R)).sum
  (s.map fun i => (s.map (gap15 R i)).sum).sum - floorBound (z/7) 7 z

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}
  {t : Choice} {f : J → ℕ}

private theorem charge_append (D : V → V → ℤ) (s u) :
    charge D (s ++ u) = charge D s + charge D u := by simp [charge]

private theorem charge_arcs (D : V → V → ℤ) (s : List V) :
    charge D (arcs s) = (s.map fun i => (s.map (D i)).sum).sum := by
  suffices ∀ r : List V, charge D (r.flatMap fun i => s.map (i, ·)) =
      (r.map fun i => (s.map (D i)).sum).sum from this s
  intro r
  induction r with
  | nil => simp [charge]
  | cons i r ih =>
    rw [List.flatMap_cons,charge_append,ih]
    simp [charge, Function.comp_def]

theorem slack_bound (hr : Reduced a b t) {R : V → V → ℤ}
    (hR : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = R i j)
    (s : List V) (hs : s.Nodup) (hm : ∀ i ∈ s, i ∈ outside) : charge (d b) (arcs s) ≤ slack t R s := by
  let S := s.toFinset
  have hmem (i : V) (h : i ∈ S) := hm i (List.mem_toFinset.mp h)
  have he (i : V) (hi : i ∈ S) : onE b a i = e15 t R i := by
    rw [onE,e15,hr.2.2,ct,ct,
      show Refine.fibre label 3 = {13,14} by decide +kernel,
      show Refine.fibre label 5 = {19,20} by decide +kernel,
      Finset.sum_insert (by decide),Finset.sum_singleton,
      Finset.sum_insert (by decide),Finset.sum_singleton]
    repeat rw [hR i (hmem i hi) _ (by decide +kernel)]
  have hg (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ S) :
      allowance b i j - (∑ w ∈ Finset.univ \ E, row b i w * row b j w) = gap15 R i j := by
    rw [allowance,hR i (hmem i hi) j (hmem j hj),gap15,
      show Finset.univ \ E = outside.toFinset by decide +kernel,
      List.sum_toFinset _ (show outside.Nodup by decide +kernel)]
    refine congrArg (fun e => _ - e) (congrArg List.sum (List.map_congr_left fun k hk => ?_))
    rw [hR i (hmem i hi) _ hk,hR j (hmem j hj) _ hk]
  have he' : (∑ i ∈ S, onE b a i) = (s.map (e15 t R)).sum := by
    rw [Finset.sum_congr rfl he,List.sum_toFinset _ hs]
  let k := (s.map (e15 t R)).sum / 7
  have H := exterior_budget hr.1 S k
  rw [square_as_pairs,he',← le_sub_iff_add_le',← Finset.sum_sub_distrib] at H
  simp_rw [← Finset.sum_sub_distrib] at H
  have haux (i j : V) :
      (allowance b i j - d b i j) - (∑ w ∈ Finset.univ \ E, row b i w * row b j w) =
      (allowance b i j - (∑ w ∈ Finset.univ \ E, row b i w * row b j w)) - d b i j :=
    sub_right_comm _ _ _
  simp_rw [haux,Finset.sum_sub_distrib] at H
  have hg' (i : V) (hi : i ∈ S) : (∑ j ∈ S, (allowance b i j -
      ∑ w ∈ Finset.univ \ E, row b i w * row b j w)) = (s.map (gap15 R i)).sum := by
    rw [Finset.sum_congr rfl (hg i hi),List.sum_toFinset _ hs]
  have hz : (∑ i ∈ S, ∑ j ∈ S, d b i j) = charge (d b) (arcs s) := by
    rw [charge_arcs,List.sum_toFinset _ hs]
    exact congrArg List.sum (List.map_congr_left fun i _ => List.sum_toFinset _ hs)
  have hh : (∑ i ∈ S, ((∑ j ∈ S, allowance b i j) -
      ∑ j ∈ S, ∑ w ∈ Finset.univ \ E, row b i w * row b j w)) =
      (s.map fun i => (s.map (gap15 R i)).sum).sum := by
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hg',List.sum_toFinset _ hs]
  rw [Finset.sum_sub_distrib] at hh
  rw [hz,hh] at H
  exact le_sub_comm.mp H


def line (p : Line) : List Arc :=
  let s : List V := if p.2 then [15,16,17,18,19,20,21] else [9,10,11,12,13,14,21]
  s.map (p.1, ·) ++ s.map (·,p.1)

def price (t : Choice) (p : Line) : ℤ :=
  2 * (mass p.1 + 1 - if p.1 = t.2.1 ∨ p.1 = t.2.2 then 1 else 0)

theorem line_eq (hr : Reduced a b t) (p : Line) :
    charge (d b) (line p) = price t p := by
  rcases p with ⟨i,x⟩
  have sym (j) : d b j i = d b i j := deficit_symm hr.1.hA _ _
  cases x
  · have H := leaf_column hr.1 i l (by decide)
    rw [hr.2.2,show col l = ([9,10,11,12,13,14,21] : List V).toFinset by decide +kernel,
      List.sum_toFinset _ (by decide +kernel)] at H
    simp only [line, Bool.false_eq_true,↓reduceIte,List.map_append,List.sum_append,price,charge,
      List.map_map,Function.comp_def,sym,two_mul]
    rw [H]
  · have H := leaf_column hr.1 i r (by decide)
    rw [hr.2.2,show col r = ([15,16,17,18,19,20,21] : List V).toFinset by decide +kernel,
      List.sum_toFinset _ (by decide +kernel)] at H
    simp only [line,↓reduceIte,List.map_append,List.sum_append,price,charge,
      List.map_map,Function.comp_def,sym,two_mul]
    rw [H]

def covered : List Arc → List Arc → Bool
  | [], _ => true
  | i :: is, js => if i.1 = i.2 then covered is js else decide (i ∈ js) && covered is (js.erase i)

private theorem covered_le {D : V → V → ℤ} (hd : ∀ i j, 0 ≤ D i j) (diag : ∀ i, D i i = 0)
    {is js : List Arc} (ok : covered is js = true) :
    charge D is ≤ charge D js := by
  induction is generalizing js with
  | nil =>
    clear ok
    induction js with
    | nil => exact le_rfl
    | cons j js ih =>
      change (0 : ℤ) ≤ D j.1 j.2 + charge D js
      exact add_nonneg (hd _ _) ih
  | cons i is ih =>
    rw [covered] at ok
    by_cases e : i.1 = i.2
    · rw [if_pos e] at ok
      change D i.1 i.2 + charge D is ≤ charge D js
      rw [e,diag,zero_add]
      exact ih ok
    rw [if_neg e,Bool.and_eq_true,decide_eq_true_eq] at ok
    have he : charge D js = charge D (i :: js.erase i) :=
      ((List.perm_cons_erase ok.1).map (fun e : Arc => D e.1 e.2)).sum_eq
    rw [he]
    change D i.1 i.2 + charge D is ≤ D i.1 i.2 + charge D (js.erase i)
    exact add_le_add le_rfl (ih ok.2)


/-- Positive leaf-column demands must fit in the negative columns and
the cut budgets. Ordered pairs retain multiplicities, including loops. -/
structure Dual where
  pos : List Line
  neg : List Line
  cuts : List (List V)

def centreArcs (i : V) : List Arc :=
  let s : List V := [7,8,13,14,19,20]
  s.map (i, ·) ++ s.map (·,i)

def priceCentre (t : Choice) (R : V → V → ℤ) (i : V) : ℤ :=
  if t ∈ twelve ∧ i ∈ outside ∧ t.2.1 ∈ outside ∧ t.2.2 ∈ outside then
    2 * (mass i + (if i = t.2.1 ∨ i = t.2.2 then 1 else 0) + R i t.2.1 + R i t.2.2)
  else 2 * mass i

theorem centreArcs_le (hr : Reduced a b t) {R : V → V → ℤ}
    (hR : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = R i j) (i : V) :
    priceCentre t R i ≤ charge (d b) (centreArcs i) := by
  have sym (j) : d b j i = d b i j := deficit_symm hr.1.hA _ _
  have H := centre_column hr.1 i
  rw [show col c = ([7,8,13,14,19,20] : List V).toFinset by decide +kernel,
    List.sum_toFinset _ (by decide +kernel)] at H
  have hm : 0 ≤ μ a b i := deficit_nonnegative hr.1.hA _ _
  have hs : 0 ≤ ∑ w, row b i w * μ a b w := by
    apply Finset.sum_nonneg
    intro w _
    have h : row b i w = 0 ∨ row b i w = 1 := hr.1.hA.binary _ _
    exact mul_nonneg (by omega) (deficit_nonnegative hr.1.hA _ _)
  simp only [centreArcs,List.map_append,List.sum_append,charge,List.map_map,
    Function.comp_def,sym]
  rw [H,priceCentre]
  split
  next h =>
    obtain ⟨ht,hi,hx,hy⟩ := h
    have hh := marked_column ht hr i
    rw [show col c = ([7,8,13,14,19,20] : List V).toFinset by decide +kernel,
      List.sum_toFinset _ (by decide +kernel),hr.2.2,hR i hi _ hx,hR i hi _ hy] at hh
    rw [H] at hh
    omega
  next => omega

def validAugmented (t : Choice) (R : V → V → ℤ) (h : Dual) (extra : List V) : Bool :=
  (h.cuts.all fun s => decide s.Nodup && s.all (fun i => decide (i ∈ outside))) &&
  covered (h.pos.flatMap line ++ extra.flatMap centreArcs) (h.neg.flatMap line ++ h.cuts.flatMap arcs) &&
  decide ((h.neg.map (price t)).sum + (h.cuts.map (slack t R)).sum < (h.pos.map (price t)).sum +
    (extra.map (priceCentre t R)).sum)

theorem validAugmented_sound (hr : Reduced a b t) {R : V → V → ℤ}
    (hR : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = R i j)
    (h : Dual) (extra : List V) (ok : validAugmented t R h extra = true) : False := by
  simp only [validAugmented,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have bound := covered_le (D := d b) (fun _ _ => deficit_nonnegative hr.1.hA _ _)
    (fun _ => deficit_diag hr.1.hA _) ok.1.2
  have lines (s : List Line) : charge (d b) (s.flatMap line) = (s.map (price t)).sum := by
    induction s with
    | nil => rfl
    | cons i s ih => rw [List.flatMap_cons,charge_append,line_eq hr,ih,List.map_cons,List.sum_cons]
  have cuts (s : List (List V)) (hs : ∀ z ∈ s, z.Nodup ∧ ∀ i ∈ z, i ∈ outside) :
      charge (d b) (s.flatMap arcs) ≤ (s.map (slack t R)).sum := by
    induction s with
    | nil => exact le_rfl
    | cons i s ih =>
      rw [List.flatMap_cons,charge_append,List.map_cons,List.sum_cons]
      have hi := hs i List.mem_cons_self
      exact add_le_add (slack_bound hr hR i hi.1 hi.2) (ih fun z hz => hs z (List.mem_cons_of_mem _ hz))
  have add (s : List V) : (s.map (priceCentre t R)).sum ≤ charge (d b) (s.flatMap centreArcs) := by
    induction s with
    | nil => exact le_rfl
    | cons i s ih =>
      rw [List.flatMap_cons,charge_append,List.map_cons,List.sum_cons]
      exact add_le_add (centreArcs_le hr hR i) ih
  rw [charge_append,charge_append,lines,lines] at bound
  exact (not_lt_of_ge ((add_le_add le_rfl (add extra)).trans
    (bound.trans (add_le_add le_rfl (cuts _ ok.1.1))))) ok.2

def validDual (t : Choice) (R : V → V → ℤ) (h : Dual) : Bool := validAugmented t R h []

theorem validDual_sound (hr : Reduced a b t) {R : V → V → ℤ}
    (hR : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = R i j)
    (h : Dual) (ok : validDual t R h = true) : False :=
  validAugmented_sound hr hR h [] ok

def checkDual (t : Choice) (f : J → ℕ) (cuts : List Dual) : Bool :=
  let m := countB t f
  let gs := columns m
  (gs.length == cuts.length) && (gs.zip cuts).all fun z =>
    validDual t (extend t f z.1 (innerB m)) z.2

theorem checkDual_sound (hr : Reduced a b t) (ht : t ∈ twelve)
    (hf : ∀ i, Represents b i (f i)) {cuts : List Dual}
    (ok : checkDual t f cuts = true) : False := by
  obtain ⟨he,hg⟩ := columns_cover hr ht hf
  simp only [checkDual,Bool.and_eq_true,beq_iff_eq] at ok
  let gs := columns (countB t f)
  obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp hg
  have hc : i < cuts.length := ok.1 ▸ hi
  have pair : (firstB b,cuts[i]) ∈ gs.zip cuts := by
    have hl : i < (gs.zip cuts).length := by simp [gs,hi,hc]
    have hp := List.getElem_mem (l := gs.zip cuts) hl
    simpa only [List.getElem_zip,gs,hi'] using hp
  have H := List.all_eq_true.mp ok.2 _ pair
  have R := extend_eq hr hf
  rw [he] at R
  exact validDual_sound hr R _ H

#print axioms checkDual_sound
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
