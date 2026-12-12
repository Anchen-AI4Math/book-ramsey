module
public import LeapsInBounds.Proofs.BookRamseyDefectPathDomain

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Project

def labelAt (i : J) := p.M.getD (9+i.val) 0
def inc (i : J) : ℤ := z (labelAt i) 0
def mark (t : Choice) (i : J) : ℤ :=
  if off i = t.2.1 ∨ off i = t.2.2 then 1 else 0

def eCount (t : Choice) (i : J) (u : ℕ) : ℤ :=
  bitCountN 3 (labelAt i) + inc i + mark t i + z u 4 + z u 5 + z u 10 + z u 11 + z u 12

def bCount (t : Choice) (i : J) (u : ℕ) : ℤ := 3 + inc i + z u 12 - eCount t i u

def room (i : J) (u : ℕ) (j : J) (w : ℕ) : ℤ :=
  (if i = j then 9 - (bitCountN 3 (labelAt i) : ℤ)
   else 4 - bitCountN 3 (labelAt i &&& labelAt j) - 2*z u j.val) - bitCountN 13 (u &&& w)

def Cut (t : Choice) (f : J → ℕ) (s : List J) (k m : ℤ) : Prop :=
  floorBound k 7 (s.map fun i => eCount t i (f i)).sum +
  floorBound m 2 (s.map fun i => bCount t i (f i)).sum ≤
  (s.map fun i => (s.map fun j => room i (f i) j (f j)).sum).sum

def Fit (t : Choice) (x y : List ℕ) (f : J → ℕ) : Prop :=
  (∀ i, f i ∈ allowed t x y i) ∧
  (∀ i j, (f i).testBit j.val = (f j).testBit i.val) ∧
  (∀ s : List J, s.Nodup → ∀ k m, Cut t f s k m)

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem inj : Function.Injective off := by
  intro i j he
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val he)

theorem exterior_sum (F : V → ℤ) :
    (∑ w ∈ Finset.univ \ W, F w) = ∑ j, F (off j) := by
  rw [show Finset.univ \ W = Finset.univ.image off by decide +kernel,
    Finset.sum_image inj.injOn]

theorem side_sum (F : V → ℤ) (s : List J) (hs : s.Nodup) :
    (∑ w ∈ s.toFinset.image off, F w) = (s.map fun i => F (off i)).sum := by
  rw [Finset.sum_image inj.injOn, List.sum_toFinset _ hs]

theorem through (f : J → ℕ) (hf : ∀ i, Represents b i (f i)) (i j : J) :
    (∑ w ∈ Finset.univ \ W, row b (off i) w * row b (off j) w) =
      (bitCountN 13 (f i &&& f j) : ℤ) := by
  rw [exterior_sum,bitCountN_eq_sum,Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hf i w,hf j w,Nat.testBit_and]
  cases hi : (f i).testBit w.val <;> cases hj : (f j).testBit w.val <;> simp [z,hi,hj]

theorem eCount_actual {t : Choice} (hr : Reduced a b t) {i : J} {u : ℕ}
    (he : Represents b i u) : onE b a (off i) = eCount t i u := by
  have e3 : ct (row b (off i)) 3 = z u 4 + z u 5 := by
    rw [ct,show Refine.fibre label 3 = {off 4,off 5} by decide +kernel,
      Finset.sum_insert (by decide),Finset.sum_singleton, he 4, he 5]
    rfl
  have e5 : ct (row b (off i)) 5 = z u 10 + z u 11 := by
    rw [ct,show Refine.fibre label 5 = {off 10,off 11} by decide +kernel,
      Finset.sum_insert (by decide),Finset.sum_singleton, he 10, he 11]
    rfl
  have hv : row b (off i) v = z u 12 := he 12
  rw [onE,e3,e5,hv,hr.2.2]
  unfold eCount
  simp only [add_assoc]
  rfl

theorem bCount_actual {t : Choice} (hr : Reduced a b t) {i : J} {u : ℕ}
    (he : Represents b i u) : onB b a (off i) = bCount t i u := by
  have hv : row b (off i) v = z u 12 := he 12
  rw [onB,hv,eCount_actual hr he]; rfl

theorem cut_actual {t : Choice} (hr : Reduced a b t) {f : J → ℕ}
    (hf : ∀ i, Represents b i (f i)) (s : List J) (hs : s.Nodup) (k m : ℤ) :
    Cut t f s k m := by
  let S := s.toFinset.image off
  have H := cross_cut hr.1 S k m
  rw [square_as_pairs] at H
  have hs₁ : (∑ i ∈ S, onE b a i) = (s.map fun i => eCount t i (f i)).sum := by
    rw [side_sum _ s hs]
    simp_rw [fun i => eCount_actual hr (hf i)]
  have hs₂ : (∑ i ∈ S, onB b a i) = (s.map fun i => bCount t i (f i)).sum := by
    rw [side_sum _ s hs]
    simp_rw [fun i => bCount_actual hr (hf i)]
  rw [hs₁,hs₂,add_assoc,← le_sub_iff_add_le',← Finset.sum_sub_distrib] at H
  simp_rw [← Finset.sum_sub_distrib] at H
  have ht (i j : J) : allowance b (off i) (off j) -
      (∑ w ∈ Finset.univ \ W, row b (off i) w * row b (off j) w) = room i (f i) j (f j) := by
    rw [through f hf,allowance,hf i j]
    simp only [inj.eq_iff]
    rfl
  rw [side_sum _ s hs] at H
  have hw (i : J) : (∑ j ∈ S, (allowance b (off i) j -
      ∑ w ∈ Finset.univ \ W, row b (off i) w * row b j w)) =
      (s.map fun j => room i (f i) j (f j)).sum := by
    rw [side_sum _ s hs]; simp_rw [ht]
  unfold Cut
  convert H using 1
  exact congrArg List.sum (List.map_congr_left fun i _ => (hw i).symm)

theorem exists_fit {t : Choice} {x y : List ℕ} (hr : Reduced a b t)
    (hx : Matches (localRow b l) x) (hy : Matches (localRow b r) y) :
    ∃ f, Fit t x y f := by
  choose f hm hf using available hr hx hy
  refine ⟨f,hm,?_,fun s hs k m => cut_actual hr hf s hs k m⟩
  intro i j
  have H := (hf i j).symm.trans ((hr.1.hA.symm _ _).trans (hf j i))
  unfold z at H
  cases hi : (f i).testBit j.val <;> cases hj : (f j).testBit i.val <;> simp [hi,hj] at H ⊢

#print axioms exists_fit
end Project
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
