module
public import LeapsInBounds.Proofs.BookRamseyDefectDoubleClose
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


abbrev p : QModel := threeCases[6].model
abbrev V := Fin p.n
abbrev Mat := V → V → ℤ
abbrev T : V := ⟨21,by decide⟩
def E : Finset V := bitmaskToFinset p.n 63
def S : Finset V := Finset.univ \ insert T E
def lab (i : V) := p.M.getD i.val 0
def mass (i : V) : ℤ := bitCountN p.m (lab i)
def ct (r : Mat) (i : V) (W : Finset V) := ∑ j ∈ W, r i j
def jointOn (r : Mat) (i j : V) (W : Finset V) := ∑ z ∈ W, r i z * r j z

theorem cardE : E.card = 6 := by decide +kernel
theorem cardS : S.card = 15 := by decide +kernel
theorem es : Disjoint E S := by decide +kernel
theorem te : T ∉ E := by decide +kernel
theorem ts : T ∉ S := by decide +kernel
theorem massE : ∀ i ∈ E, mass i = 0 := by decide +kernel
theorem massS : ∀ i ∈ S, mass i = 1 := by decide +kernel

theorem splitSum (u : V → ℤ) :
    (∑ i, u i) = u T + (∑ i ∈ E, u i) + (∑ i ∈ S, u i) := by
  have H := Finset.sum_sdiff (Finset.subset_univ (insert T E)) (f := u)
  rw [Finset.sum_insert te] at H
  unfold S
  omega

theorem excess_sum (u : V → ℤ) : (∑ i, p.excess i * u i) = 2*u T - ∑ i ∈ E, u i := by
  have H : ∀ i : V, p.excess i = (if i = T then 2 else 0) - (if i ∈ E then 1 else 0) :=
    by decide +kernel
  simp_rw [H,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib]
  simp

structure Frame (r : Mat) : Prop where
  bit : ∀ i j, r i j = 0 ∨ r i j = 1
  sym : ∀ i j, r i j = r j i
  loop : ∀ i, r i i = 0
  deg : ∀ i, (∑ j, r i j) = 9 - mass i
  cost : ∀ i, 2*mass i + 2*r i T ≤ ct r i E
  pair : ∀ i j, i ≠ j → jointOn r i j Finset.univ + 2*r i j +
    (bitCountN p.m (lab i &&& lab j) : ℤ) ≤ 4

variable {A : Fin 25 → Fin 25 → ℤ}
    {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
    {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem actual (hr : RealizedQuot p A a b) :
    Frame (fun i j => A (b i).1 (b j).1) := by
  refine ⟨fun _ _ => hr.hA.binary _ _,fun _ _ => hr.hA.symm _ _,fun _ => hr.hA.loopless _,
    hr.highDegree,?_,?_⟩
  · intro i
    have H := hr.adj_excess i
    rw [excess_sum (fun j => A (b i).1 (b j).1)] at H
    have eq : ∀ i : V, (∑ k : Fin p.m, (p.hiCap (lab i) k.val : ℤ)) -
        (9 - bitCountN p.m (lab i)) = -(2*mass i) := by decide +kernel
    unfold lab at eq
    rw [eq i] at H
    dsimp only [ct]
    omega
  · intro i j hij
    have H := hr.highPair i j hij
    have := deficit_nonnegative hr.hA (b i).1 (b j).1
    dsimp only [joint,jointOn,lab,V] at H ⊢
    omega

variable {r : Mat} {i j : V}
namespace Frame
variable (h : Frame r)
include h

theorem nn (i j) : 0 ≤ r i j := by have := h.bit i j; omega

theorem ti (hi : i ∈ E) : r T i = 1 := by
  have h₁ := h.cost T
  rw [show mass T = 3 by decide +kernel,h.loop] at h₁
  by_contra hn
  have le (j) (_ : j ∈ E) : r T j ≤ 1 := by have := h.bit T j; omega
  have hl := Finset.sum_lt_sum le ⟨i,hi,lt_of_le_of_ne (le i hi) hn⟩
  rw [Finset.sum_const,cardE,nsmul_eq_mul] at hl
  unfold ct at h₁
  omega

theorem tj (hi : i ∈ S) : r T i = 0 := by
  have h₁ := h.cost T
  have h₂ := h.deg T
  rw [splitSum,h.loop,show mass T = 3 by decide +kernel] at h₂
  rw [show mass T = 3 by decide +kernel,h.loop] at h₁
  have h₃ : r T i ≤ ct r T S := Finset.single_le_sum (fun _ _ => h.nn _ _) hi
  have := h.nn T i
  unfold ct at h₁ h₃
  omega

theorem anchor (i) : jointOn r T i Finset.univ = ct r i E := by
  have he := Finset.sum_congr (s₁ := E) rfl (fun z hz =>
    show r T z * r i z = r i z by rw [h.ti hz,one_mul])
  have hs : (∑ z ∈ S, r T z * r i z) = 0 :=
    Finset.sum_eq_zero fun z hz => by rw [h.tj hz,zero_mul]
  rw [jointOn,splitSum,h.loop,zero_mul,he,hs,zero_add,add_zero]
  rfl

theorem empty (hi : i ∈ E) : ct r i E = 2 ∧ ct r i S = 6 := by
  have hl := h.cost i
  have hu := h.pair T i (fun he => te (he.symm ▸ hi))
  have hd := h.deg i
  rw [massE i hi,h.sym i T,h.ti hi] at hl
  rw [h.anchor,h.ti hi] at hu
  rw [massE i hi,splitSum,h.sym i T,h.ti hi] at hd
  change 1 + ct r i E + ct r i S = _ at hd
  omega

theorem single (hi : i ∈ S) : 2 ≤ ct r i E ∧ ct r i E ≤ 3 ∧ ct r i E + ct r i S = 8 := by
  have hl := h.cost i
  have hu := h.pair T i (fun he => ts (he.symm ▸ hi))
  have hd := h.deg i
  rw [massS i hi,h.sym i T,h.tj hi] at hl
  have hc : ∀ z ∈ S, bitCountN p.m (lab T &&& lab z) = 1 := by decide +kernel
  rw [h.anchor,h.tj hi,hc i hi] at hu
  rw [massS i hi,splitSum,h.sym i T,h.tj hi] at hd
  change 0 + ct r i E + ct r i S = _ at hd
  omega

end Frame
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor
