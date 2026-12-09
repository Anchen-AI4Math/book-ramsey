module
public import EightCyclePages
public import Mathlib.Data.Nat.Bits

@[expose] public section
namespace LeapsInBounds.Proofs.EightCycleMasks

open BookRamseyPageCaps BookRamseyCover EightCyclePages

/-- Little-endian encoding, with no bits outside the indicated width. -/
def pack : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k+1, f => Nat.bit (f 0) (pack k (fun i => f (i+1)))

theorem pack_bit (k : Nat) (f : Nat → Bool) (i : Nat) (h : i < k) :
    (pack k f).testBit i = f i := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i =>
      rw [pack, Nat.testBit_bit_succ]
      exact ih _ i (by omega)

theorem pack_lt (k : Nat) (f : Nat → Bool) : pack k f < 2^k := by
  induction k generalizing f with
  | zero => simp [pack]
  | succ k ih =>
    have small := ih (fun i => f (i+1))
    rw [pack, Nat.bit_val, Nat.pow_succ]
    cases hf : f 0 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

noncomputable def redAt (G : SimpleGraph (Fin 25)) (u : Fin 25) (j : Nat) : Bool := by
  classical
  exact if h : j < 25 then decide (G.Adj u ⟨j,h⟩) else false

noncomputable def mask (G : SimpleGraph (Fin 25)) (u : Fin 25) (base width : Nat) :=
  pack width (fun i => redAt G u (base+i))

theorem mask_bit {G : SimpleGraph (Fin 25)} {u : Fin 25} {base width i : Nat}
    (hi : i < width) (bound : base+width ≤ 25) :
    (mask G u base width).testBit i = true ↔ G.Adj u ⟨base+i, by omega⟩ := by
  classical
  simp [mask, pack_bit _ _ _ hi, redAt, show base+i < 25 by omega]

def common (width a b : Nat) := (List.range width).countP (fun i => a.testBit i && b.testBit i)

noncomputable def window (G : SimpleGraph (Fin 25)) (u v : Fin 25) (base width : Nat) :=
  (commonPages G u v).filter (fun w => base ≤ w.val ∧ w.val < base+width)

theorem common_eq_window (G : SimpleGraph (Fin 25)) (u v : Fin 25) (base width : Nat)
    (endpt : base+width ≤ 25) :
    common width (mask G u base width) (mask G v base width) =
      (window G u v base width).card := by
  classical
  let bits := fun i => (mask G u base width).testBit i && (mask G v base width).testBit i
  let chosen := ((List.range width).filter bits).toFinset
  have sel {i : Nat} : i ∈ chosen ↔ i < width ∧ bits i = true := by
    simp [chosen, List.mem_range]
  have agree (i : Nat) (hi : i < width) :
      bits i = true ↔ G.Adj u ⟨base+i, by omega⟩ ∧ G.Adj v ⟨base+i, by omega⟩ := by
    simp only [bits, Bool.and_eq_true, mask_bit hi endpt]
  have loc {w : Fin 25} : w ∈ window G u v base width ↔
      (G.Adj u w ∧ G.Adj v w) ∧ base ≤ w.val ∧ w.val < base+width := by
    simp [window, commonPages]
  have eq : (window G u v base width).card = chosen.card := by
    apply Finset.card_bij (fun w _ => w.val - base)
    · intro w hw
      obtain ⟨adj,lo,hi⟩ := loc.mp hw
      have inside : w.val-base < width := by omega
      apply sel.mpr
      refine ⟨inside,(agree _ inside).mpr ?_⟩
      have back : (⟨base+(w.val-base),by omega⟩ : Fin 25) = w := Fin.ext (by dsimp; omega)
      simpa only [back] using adj
    · intro w hw z hz he
      have low1 := (loc.mp hw).2.1
      have low2 := (loc.mp hz).2.1
      apply Fin.ext
      change w.val - base = z.val - base at he
      omega
    · intro i hi
      obtain ⟨inside,chosenBit⟩ := sel.mp hi
      let w : Fin 25 := ⟨base+i,by omega⟩
      refine ⟨w,loc.mpr ⟨(agree _ inside).mp chosenBit,?_,?_⟩,?_⟩ <;> dsimp [w] <;> omega
  rw [eq]
  change (List.range width).countP bits = ((List.range width).filter bits).toFinset.card
  rw [List.toFinset_card_of_nodup ((List.nodup_range).filter _), List.countP_eq_length_filter]

theorem mask_common_cap {G : SimpleGraph (Fin 25)} (caps : PageCaps 3 10 G)
    {u v : Fin 25} (different : u ≠ v) (du : (redNeighbors G u).card = 9)
    (dv : (redNeighbors G v).card = 9) (root : ¬(G.Adj u 0 ∧ G.Adj v 0)) :
    common 8 (mask G u 1 8) (mask G v 1 8) +
      common 16 (mask G u 9 16) (mask G v 9 16) ≤ redLimit G u v := by
  classical
  rw [common_eq_window G u v 1 8 (by decide), common_eq_window G u v 9 16 (by decide)]
  have ring : window G u v 1 8 =
      (commonPages G u v).filter (fun w => 0 < w.val ∧ w.val < 9) := by
    apply Finset.ext
    intro w
    simp only [window, Finset.mem_filter] <;> exact Iff.rfl
  have outer : window G u v 9 16 =
      (commonPages G u v).filter (fun w => 9 ≤ w.val) := by
    apply Finset.ext
    intro w
    simp only [window, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, w.isLt⟩⟩
  rw [ring, outer]
  exact ring_exterior_cap caps different du dv root

theorem exterior_symm (G : SimpleGraph (Fin 25)) (i j : Fin 16) :
    (mask G ⟨9+i.val, by omega⟩ 9 16).testBit j.val =
      (mask G ⟨9+j.val, by omega⟩ 9 16).testBit i.val := by
  apply Bool.eq_iff_iff.mpr
  rw [mask_bit (base := 9) j.isLt (by decide), mask_bit (base := 9) i.isLt (by decide)]
  exact G.adj_comm _ _

end LeapsInBounds.Proofs.EightCycleMasks

