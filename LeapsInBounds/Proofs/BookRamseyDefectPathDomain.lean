module
public import LeapsInBounds.Proofs.BookRamseyDefectPathCodes
public import LeapsInBounds.Proofs.BookRamseyDefectPathMoments

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


namespace Project
abbrev J := Fin 13
def off (i : J) : V := ⟨9+i.val, by change _ < 22; omega⟩
def pivot : J := 12
def lhs (i : Fin 6) : J := ⟨i.val, by omega⟩
def rhs (i : Fin 6) : J := ⟨6+i.val, by omega⟩

theorem all : ∀ i : J, (∃ j, i = lhs j) ∨ (∃ j, i = rhs j) ∨ i = pivot := by decide +kernel
theorem left (i : Fin 6) : off (lhs i) = pos l i := by revert i; decide +kernel
theorem right (i : Fin 6) : off (rhs i) = pos r i := by revert i; decide +kernel

def z (u j : ℕ) : ℤ := if u.testBit j then 1 else 0
def pack (x y : ℕ) (p : Bool) : ℕ :=
  maskOfCond 13 fun j =>
    if j < 6 then x.testBit j else if j < 12 then y.testBit (j-6) else p

def allowed (t : Choice) (x y : List ℕ) (i : J) : List ℕ :=
  let h := bit t.1 (off i)
  if i.val < 6 then
    let own := x.getD i.val 0
    ((List.range 64).filter fun u => bitCountN 6 u == bitCountN 6 own + 1).map
      (fun u => pack own u h)
  else if i.val < 12 then
    let own := y.getD (i.val-6) 0
    ((List.range 64).filter fun u => bitCountN 6 u == bitCountN 6 own + 1).map
      (fun u => pack u own h)
  else [t.1 >>> 9]

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def Represents (b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}) (i : J) (u : ℕ) :=
  ∀ j : J, row b (off i) (off j) = z u j.val

theorem packing (i : J) {x y : ℕ} {p : Bool}
    (h₁ : ∀ j : Fin 6, row b (off i) (pos l j) = z x j.val)
    (h₂ : ∀ j : Fin 6, row b (off i) (pos r j) = z y j.val)
    (h₃ : row b (off i) v = if p then 1 else 0) : Represents b i (pack x y p) := by
  intro j
  unfold z pack
  rw [testBit_maskOfCond,if_pos j.isLt]
  rcases all j with ⟨k,rfl⟩|⟨k,rfl⟩|rfl
  · rw [left,if_pos (show (lhs k).val < 6 from k.isLt)]
    exact h₁ k
  · rw [right, if_neg (show ¬ (rhs k).val < 6 by unfold rhs; dsimp; omega),
      if_pos (show (rhs k).val < 12 by unfold rhs; dsimp; omega),
      show (rhs k).val - 6 = k.val by unfold rhs; dsimp; omega]
    exact h₂ k
  · rw [if_neg (show ¬ pivot.val < 6 by decide),if_neg (show ¬ pivot.val < 12 by decide)]
    exact h₃

theorem across_code (h : RealizedQuot p A a b) (w : V) {i j : I}
    (hi : i ≠ c) (hj : j ≠ c) (hn : i ≠ j) (hw : w ∈ side i)
    {own : ℕ} (ho : ∀ k : Fin 6, row b w (pos i k) = z own k.val) :
    ∃ u : ℕ, u < 64 ∧ bitCountN 6 u = bitCountN 6 own + 1 ∧
      ∀ k : Fin 6, row b w (pos j k) = z u k.val := by
  let f := fun k : ℕ => if hk : k < 6 then decide (row b w (pos j ⟨k,hk⟩) = 1) else false
  let u := maskOfCond 6 f
  have hu (k : Fin 6) : row b w (pos j k) = z u k.val := by
    have hb : row b w (pos j k) = 0 ∨ row b w (pos j k) = 1 := h.hA.binary _ _
    unfold z u
    rw [testBit_maskOfCond,if_pos k.isLt]
    unfold f
    rw [dif_pos k.isLt]
    rcases hb with he|he <;> simp [he]
  refine ⟨u,maskOfCond_lt _ _,?_,hu⟩
  have cnt (e : I) (he : e ≠ c) (m : ℕ)
      (hm : ∀ k : Fin 6, row b w (pos e k) = z m k.val) :
      (bitCountN 6 m : ℤ) = inside b e w := by
    rw [inside,← sum_side e he,bitCountN_eq_sum,Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hm]; simp [z]
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,Nat.cast_one,cnt j hj u hu,cnt i hi own ho,across_degree h hi hj hn hw]

theorem available {t : Choice} {x y : List ℕ} (hr : Reduced a b t)
    (hx : Matches (localRow b l) x) (hy : Matches (localRow b r) y)
    (i : J) : ∃ u ∈ allowed t x y i, Represents b i u := by
  have hp (j : J) : row b (off j) v = if bit t.1 (off j) then 1 else 0 :=
    (hr.1.hA.symm _ _).trans (congrFun hr.2.1 _)
  rcases all i with ⟨k,rfl⟩ | ⟨k,rfl⟩ | rfl
  · have ho : ∀ j : Fin 6, row b (off (lhs k)) (pos l j) = z (x.getD k.val 0) j.val := by
      rw [left]; exact hx k
    obtain ⟨u,hu,hs,hq⟩ := across_code hr.1 _ (i:=l) (j:=r) (by decide) (by decide)
      (by decide) (by rw [left]; exact (indexed l (by decide)).1 k) ho
    refine ⟨_,?_,packing _ ho hq (hp _)⟩
    rw [allowed,if_pos (show (lhs k).val < 6 from k.isLt)]
    exact List.mem_map_of_mem (a:=u) (List.mem_filter.mpr ⟨List.mem_range.mpr hu,beq_iff_eq.mpr hs⟩)
  · have ho : ∀ j : Fin 6, row b (off (rhs k)) (pos r j) = z (y.getD k.val 0) j.val := by
      rw [right]; exact hy k
    obtain ⟨u,hu,hs,hq⟩ := across_code hr.1 _ (i:=r) (j:=l) (by decide) (by decide)
      (by decide) (by rw [right]; exact (indexed r (by decide)).1 k) ho
    refine ⟨_,?_,packing _ hq ho (hp _)⟩
    rw [allowed, if_neg (show ¬ (rhs k).val < 6 by unfold rhs; dsimp; omega),
      if_pos (show (rhs k).val < 12 by unfold rhs; dsimp; omega),
      show (rhs k).val - 6 = k.val by unfold rhs; dsimp; omega]
    exact List.mem_map_of_mem (a:=u) (List.mem_filter.mpr ⟨List.mem_range.mpr hu,beq_iff_eq.mpr hs⟩)
  · refine ⟨t.1 >>> 9,by simp [allowed,pivot],?_⟩
    intro j
    rw [show off pivot = v by rfl,hr.2.1,val,bit,z,Nat.testBit_shiftRight]
    rfl

#print axioms available
end Project
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
