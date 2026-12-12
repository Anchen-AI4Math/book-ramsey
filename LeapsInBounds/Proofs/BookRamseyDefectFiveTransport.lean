module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveData
public import Mathlib.Data.Fintype.Fin

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

def Raw.back (x : Raw) (t : ℕ) : ℕ :=
  maskOfCond 5 fun i => if hi : i < 5 then t.testBit (x.q ⟨i,hi⟩).val else false

theorem Raw.back_lt (x : Raw) (t : ℕ) : x.back t < 32 :=
  maskOfCond_lt 5 fun i => if hi : i < 5 then t.testBit (x.q ⟨i,hi⟩).val else false

def Raw.valid (K : List ℕ) (x : Raw) : Prop :=
  (∀ i, x.p (x.q i) = i ∧ x.q (x.p i) = i) ∧
  (∀ i j, entry K (x.p i) (x.p j) = entry x.design.K i j) ∧
  (∀ t : Fin 32, (x.design.M.count t.val : ℤ) = x.counts.getD (x.back t.val) 0)

instance (K : List ℕ) (x : Raw) : Decidable (Raw.valid K x) := by
  unfold Raw.valid; infer_instance

def Design.valid (c : Design) : Prop :=
  c.K.length = 5 ∧ c.M.length = 20 ∧
  (∀ v : Fin 20, c.M.getD v.val 0 < 32) ∧ c.M.Pairwise (· ≤ ·) ∧
  (rootLabels c.model).Pairwise (· < ·)

instance (c : Design) : Decidable c.valid := by unfold Design.valid; infer_instance

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem designs_checked : designs.all (fun c => decide c.valid) = true := by decide +kernel

private theorem mask_ext : ∀ t u : Fin 32, (∀ i : Fin 5,
    t.val.testBit i.val = u.val.testBit i.val) → t.val = u.val := by decide +kernel

variable {A : Fin 25 → Fin 25 → ℤ}

theorem back_spec (x : Raw) (hi : ∀ i, x.p (x.q i) = i ∧ x.q (x.p i) = i)
    (a : Fin 5 ≃ {u // u ∈ lowVertices A}) (t : Fin 32) :
    let p : Equiv.Perm (Fin 5) := ⟨x.p, x.q, fun i => (hi i).2, fun i => (hi i).1⟩
    spectrum (p.trans a) t.val = spectrum a (x.back t.val) := by
  intro p
  unfold spectrum
  congr 2
  ext v
  simp only [Finset.mem_filter]
  have hm (i : Fin 5) :
      (lowMask (p.trans a) v).testBit i.val = (lowMask a v).testBit (x.p i).val := by
    unfold lowMask
    rw [BookRamseyOneLow112.testBit_sum_pow2_8, BookRamseyOneLow112.testBit_sum_pow2_8]
    simp [i.isLt, (x.p i).isLt, p]
    rfl
  have hb (i : Fin 5) : (x.back t.val).testBit i.val = t.val.testBit (x.q i).val := by
    unfold Raw.back
    rw [testBit_maskOfCond]; simp [i.isLt]
  apply and_congr_right
  intro _
  constructor
  · intro he
    apply mask_ext ⟨_,lowMask_lt a v⟩ ⟨_,x.back_lt t.val⟩
    intro i
    change (lowMask a v).testBit i.val = (x.back t.val).testBit i.val
    rw [hb, ← he, hm, (hi i).1]
  · intro he
    apply mask_ext ⟨_,lowMask_lt (p.trans a) v⟩ t
    intro i
    change (lowMask (p.trans a) v).testBit i.val = t.val.testBit i.val
    rw [hm, he, hb, (hi i).2]

def Occurs (A : Fin 25 → Fin 25 → ℤ) (c : Design) : Prop :=
  ∃ (a : Fin c.model.m ≃ {u // u ∈ lowVertices A})
    (b : Fin c.model.n ≃ {u // u ∈ Finset.univ \ lowVertices A}),
    RealizedQuot c.model A a b ∧ (rootLabels c.model).Pairwise (· < ·)

theorem frequency_count (q : QModel) (hlen : q.M.length = q.n) (t : ℕ) :
    q.frequency t = (q.M.count t : ℤ) := by
  let v : List.Vector ℕ q.n := ⟨q.M,hlen⟩
  have hv (i : Fin q.n) : q.M.getD i.val 0 = v.get i := by
    have hi : i.val < q.M.length := hlen.symm ▸ i.isLt
    simp [List.getD_eq_getElem?_getD, hi, v, List.Vector.get]
  unfold QModel.frequency
  simp_rw [hv]
  exact congrArg Nat.cast (Fin.card_filter_univ_eq_vector_get_eq_count t v).symm

theorem realize_raw (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (a : Fin 5 ≃ {u // u ∈ lowVertices A}) (K : List ℕ)
    (hk : ∀ i j, A (a i).1 (a j).1 = entry K i j)
    (rows : List Raw) (ok : rows.all (fun x => decide (Raw.valid K x)) = true)
    (hit : hasRow rows (hist (spectrum a)) = true) :
    ∃ c ∈ designs, Occurs A c := by
  obtain ⟨x,hx,hh⟩ := List.any_eq_true.mp hit
  have he : x.counts = hist (spectrum a) := beq_iff_eq.mp hh
  obtain ⟨hi,hk',hf⟩ := of_decide_eq_true (List.all_eq_true.mp ok x hx)
  have hm : x.design ∈ designs := List.getElem_mem (l := designs) (n := x.id.val) x.id.isLt
  obtain ⟨hklen,hmlen,hb,_,hs⟩ := of_decide_eq_true (List.all_eq_true.mp designs_checked _ hm)
  let p : Equiv.Perm (Fin 5) := ⟨x.p, x.q, fun i => (hi i).2, fun i => (hi i).1⟩
  have hK : ∀ i j, A (a (x.p i)).1 (a (x.p j)).1 = entry x.design.K i j :=
    fun i j => (hk _ _).trans (hk' i j)
  have hF (t : ℕ) (ht : t < 32) :
      x.design.model.frequency t = spectrum (p.trans a) t := by
    rw [frequency_count _ hmlen]
    change (x.design.M.count t : ℤ) = _
    rw [hf ⟨t,ht⟩, he]
    exact (hist_index (spectrum a) ⟨x.back t, x.back_lt t⟩).trans
      (back_spec x hi a ⟨t,ht⟩).symm
  obtain ⟨b,hr⟩ := realize_of_spectrum h d x.design.model (Or.inr rfl)
    hklen hmlen (p.trans a) hK hb hF
  exact ⟨x.design, hm, p.trans a, b, hr, hs⟩

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

