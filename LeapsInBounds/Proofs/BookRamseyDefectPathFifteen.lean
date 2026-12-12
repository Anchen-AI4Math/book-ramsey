module
public import LeapsInBounds.Proofs.BookRamseyDefectPathCuts13

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

local instance : NeZero p.n := ⟨by decide⟩

/-- The two centre-only rows and the thirteen original rows. -/
def outside : List V := [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

def readJ (i : V) : J := ⟨(i.val - 9)%13, Nat.mod_lt _ (by decide)⟩

/-- The first centre-only row determines the second by subtraction. -/
def extend (t : Choice) (f : J → ℕ) (g : J → ℤ) (β : ℤ) (i j : V) : ℤ :=
  let x := readJ i
  let y := readJ j
  if i = 7 then (if j = 7 then 0 else if j = 8 then β else g y)
  else if i = 8 then (if j = 7 then β else if j = 8 then 0 else bCount t y (f y) - g y)
  else if j = 7 then g x
  else if j = 8 then bCount t x (f x) - g x
  else z (f x) y.val

def e15 (t : Choice) (R : V → V → ℤ) (i : V) : ℤ :=
  mass i + p.incM i c + (if i = t.2.1 ∨ i = t.2.2 then 1 else 0) +
  (R i 13 + R i 14) + (R i 19 + R i 20) + R i v

def gap15 (R : V → V → ℤ) (i j : V) : ℤ :=
  (if i = j then 9 - mass i else 4 - bitCountN p.m (label i &&& label j) - 2 * R i j) -
    (outside.map fun k => R i k * R j k).sum

def passes15 (t : Choice) (R : V → V → ℤ) (s : List V) : Bool :=
  let z := (s.map (e15 t R)).sum
  decide (floorBound (z/7) 7 z ≤ (s.map fun i => (s.map (gap15 R i)).sum).sum)

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}
  {t : Choice} {f : J → ℕ}

theorem both (hr : Reduced a b t) (hf : ∀ i, Represents b i (f i)) (i : J) :
    row b (off i) 7 + row b (off i) 8 = bCount t i (f i) := by
  have hs := (blocks hr.1 (off i)).2.2.2
  rw [W, Finset.sum_union (by decide +kernel),show Refine.fibre label 1 = {7,8} by decide +kernel,
    Finset.sum_insert (by decide),Finset.sum_singleton] at hs
  rw [← bCount_actual hr (hf i)]
  have he : (∑ w ∈ Refine.fibre label 0, row b (off i) w) = onE b a (off i) :=
    empty_neighbours hr.1 _
  rw [he] at hs
  unfold onB
  exact eq_sub_of_add_eq' hs

def firstB (b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}) (i : J) := row b (off i) 7

theorem extend_eq (hr : Reduced a b t) (hf : ∀ i, Represents b i (f i)) :
    ∀ i ∈ outside, ∀ j ∈ outside, row b i j = extend t f (firstB b) (row b 7 8) i j := by
  have parts : ∀ i ∈ outside, i = 7 ∨ i = 8 ∨ ∃ j, i = off j := by decide +kernel
  have facts : ∀ i, off i ≠ 7 ∧ off i ≠ 8 ∧ readJ (off i) = i := by decide +kernel
  have other (i : J) : row b (off i) 8 = bCount t i (f i) - firstB b i := by
    unfold firstB
    have := both hr hf i
    omega
  have sym (i j) : row b i j = row b j i := hr.1.hA.symm _ _
  have loop (i) : row b i i = 0 := hr.1.hA.loopless _
  intro i hi j hj
  rcases parts i hi with rfl|rfl|⟨u,rfl⟩ <;>
    rcases parts j hj with rfl|rfl|⟨w,rfl⟩ <;>
    simp only [extend, show (8:V) ≠ 7 by decide,
      fun k => (facts k).1,fun k => (facts k).2.1, fun k => (facts k).2.2,
      ↓reduceIte,loop]
  · exact sym 7 _
  · exact sym 8 _
  · exact (sym 8 _).trans (other _)
  · rfl
  · exact other _
  · exact hf _ _

theorem cut15 (hr : Reduced a b t) {R : V → V → ℤ}
    (hR : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = R i j)
    (s : List V) (hs : s.Nodup) (hm : ∀ i ∈ s, i ∈ outside) : passes15 t R s = true := by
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
  have H := exterior_cut hr.1 S k
  rw [square_as_pairs,he',← le_sub_iff_add_le',← Finset.sum_sub_distrib] at H
  simp_rw [← Finset.sum_sub_distrib] at H
  have hg' (i : V) (hi : i ∈ S) : (∑ j ∈ S, (allowance b i j -
      ∑ w ∈ Finset.univ \ E, row b i w * row b j w)) = (s.map (gap15 R i)).sum := by
    rw [Finset.sum_congr rfl (hg i hi),List.sum_toFinset _ hs]
  rw [Finset.sum_congr rfl hg',List.sum_toFinset _ hs] at H
  exact decide_eq_true H

private theorem sumsB (hr : Reduced a b t) (ht : t ∈ twelve) (w : V) (hw : w = 7 ∨ w = 8) :
    let q := fun i => row b (off i) w
    q 0 + q 1 + q 2 + q 3 + q 4 + q 5 + q 12 = 2 ∧
    q 6 + q 7 + q 8 + q 9 + q 10 + q 11 + q 12 = 2 ∧
    row b 7 w + row b 8 w + q 4 + q 5 + q 10 + q 11 = 2 := by
  have hh := (show ∀ t ∈ twelve, ∀ i : V, i = 7 ∨ i = 8 → cap i l = 2 ∧ cap i r = 2 ∧ cap i c = 2 ∧
      (if i = t.2.1 ∨ i = t.2.2 then (1:ℤ) else 0) = 0
      by decide +kernel) t ht w hw
  have sym (i) : row b w i = row b i w := hr.1.hA.symm _ _
  have hl := mixed hr.1 w l
  have hu := mixed hr.1 w r
  have hc := mixed hr.1 w c
  rw [hh.1,if_neg (show l ≠ c by decide),sub_zero,
    show col l = ([off 0,off 1,off 2,off 3,off 4,off 5,off 12] : List V).toFinset by decide +kernel,
    List.sum_toFinset _ (by decide +kernel)] at hl
  rw [hh.2.1,if_neg (show r ≠ c by decide),sub_zero,
    show col r = ([off 6,off 7,off 8,off 9,off 10,off 11,off 12] : List V).toFinset by decide +kernel,
    List.sum_toFinset _ (by decide +kernel)] at hu
  rw [hh.2.2.1,if_pos rfl,hr.2.2,hh.2.2.2,sub_zero,
    show col c = ([7,8,off 4,off 5,off 10,off 11] : List V).toFinset by decide +kernel,
    List.sum_toFinset _ (by decide +kernel)] at hc
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,sym] at hl hu hc
  simpa only [add_assoc] using And.intro hl (And.intro hu hc)

/-- The mixed leaf and centre counts, with the common edge of B explicit. -/
theorem column_laws (hr : Reduced a b t) (ht : t ∈ twelve) :
    let g := firstB b
    let q := fun i => row b (off i) 8
    (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧ (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
    g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 12 = 2 ∧
    g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 = 2 ∧
    row b 7 8 + g 4 + g 5 + g 10 + g 11 = 2 ∧
    row b 7 8 + q 4 + q 5 + q 10 + q 11 = 2 := by
  have bounds (w z) : 0 ≤ row b w z ∧ row b w z ≤ 1 := by
    have hb : row b w z = 0 ∨ row b w z = 1 := hr.1.hA.binary _ _
    omega
  obtain ⟨hl,hu,hc⟩ := sumsB hr ht 7 (.inl rfl)
  have he := (sumsB hr ht 8 (.inr rfl)).2.2
  rw [show row b 7 7 = 0 from hr.1.hA.loopless _,zero_add,
    show row b 8 7 = row b 7 8 from hr.1.hA.symm _ _] at hc
  rw [show row b 8 8 = 0 from hr.1.hA.loopless _,add_zero] at he
  exact ⟨fun _ => bounds _ _,fun _ => bounds _ _,hl,hu,hc,he⟩

#print axioms cut15
#print axioms column_laws
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
