module
public import LeapsInBounds.Proofs.BookRamseyDefectPairs
public import LeapsInBounds.Proofs.LabelFiberTransport
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Refine
open LeapsInBounds.Proofs.BookRamseyMaxNine

variable {n : ℕ} {ι : Type} [DecidableEq ι]

def fibre (c : Fin n → ι) (i : ι) :=
  Finset.univ.filter fun w => c w = i

def degree (c : Fin n → ι) (f : Fin n → Bool) (i : ι) :=
  ((fibre c i).filter fun w => f w = true).card

def first (c : Fin n → ι) (k : ι → ℕ) (i : ι) :=
  (((fibre c i).sort (· ≤ ·)).take (k i)).toFinset

def prefixRow (c : Fin n → ι) (k : ι → ℕ) (w : Fin n) :=
  decide (w ∈ first c k (c w))

theorem first_sub (c : Fin n → ι) (k : ι → ℕ) (i : ι) :
    first c k i ⊆ fibre c i := by
  intro w h
  exact (Finset.mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp h))

theorem prefix_degree (c : Fin n → ι) (f : Fin n → Bool) (i : ι) :
    degree c (prefixRow c (degree c f)) i = degree c f i := by
  have e : (fibre c i).filter (fun w => prefixRow c (degree c f) w = true) =
      first c (degree c f) i := by
    ext w
    rw [Finset.mem_filter]
    by_cases h : w ∈ fibre c i
    · have hw := (Finset.mem_filter.mp h).2
      simp [h, prefixRow, hw]
    · exact iff_of_false (fun m => h m.1) (fun m => h (first_sub _ _ _ m))
  have le : degree c f i ≤ (fibre c i).card := Finset.card_le_card (Finset.filter_subset _ _)
  unfold degree at *
  rw [e]
  unfold first
  rw [List.toFinset_card_of_nodup (Finset.sort_nodup _ _).take,
    List.length_take, Finset.length_sort, min_eq_left le]

theorem recolor (c : Fin n → ι) (f g : Fin n → Bool)
    (h : ∀ i, degree c g i = degree c f i) :
    ∃ σ : Equiv.Perm (Fin n), (∀ w, c (σ w) = c w) ∧ (∀ w, f (σ w) = g w) := by
  have eq (i : ι) (b : Bool) :
      (Finset.univ.filter (fun w => (c w, g w) = (i,b))).card =
        (Finset.univ.filter (fun w => (c w, f w) = (i,b))).card := by
    have hi := h i
    unfold degree fibre at hi
    simp only [Finset.filter_filter] at hi
    cases b with
    | true => simpa only [Prod.mk.injEq] using hi
    | false =>
      have aux (a : Fin n → Bool) := Finset.card_filter_add_card_filter_not
        (s := fibre c i) (fun w => a w = true)
      have hg := aux g
      have hf := aux f
      simp only [fibre,Finset.filter_filter,Bool.not_eq_true] at hg hf
      simp only [Prod.mk.injEq]
      omega
  obtain ⟨σ,hs⟩ := LabelFiberTransport.exists_equiv_of_fiber_counts
    (fun w => (c w,g w)) (fun w => (c w,f w)) (fun t => eq t.1 t.2)
  exact ⟨σ, fun w => congrArg Prod.fst (hs w),fun w => congrArg Prod.snd (hs w)⟩

/-- The pivot has its own label, so it cannot be moved into its own neighbourhood. -/
def mark (c : Fin n → ι) (v w : Fin n) := (c w, decide (w = v))

theorem canonical (c : Fin n → ι) (v : Fin n) (f : Fin n → Bool) :
    ∃ σ : Equiv.Perm (Fin n), σ v = v ∧ (∀ w, c (σ w) = c w) ∧
      ∀ w, f (σ w) = prefixRow (mark c v) (degree (mark c v) f) w := by
  obtain ⟨σ,hs,he⟩ := recolor (mark c v) f _ (prefix_degree _ _)
  refine ⟨σ,?_,fun w => congrArg Prod.fst (hs w),he⟩
  simpa [mark] using congrArg Prod.snd (hs v)

theorem degree_mark (c : Fin n → ι) (v : Fin n) (f : Fin n → Bool) (hz : f v = false) :
    degree (mark c v) f = fun j => if j.2 then 0 else degree c f j.1 := by
  funext ⟨i,b⟩
  cases b with
  | true =>
    simp only [degree, fibre, mark, Finset.filter_filter, Prod.mk.injEq, decide_eq_true_eq]
    change _ = 0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w m
    have e := (Finset.mem_filter.mp m).2
    have ew : w = v := e.1.2
    have hw : f w = true := e.2
    simp [ew,hz] at hw
  | false =>
    simp only [degree, fibre, mark, Finset.filter_filter, Prod.mk.injEq]
    change _ = (Finset.univ.filter (fun w => c w = i ∧ f w = true)).card
    congr 1
    ext w
    by_cases e : w = v <;> simp [e,hz]

theorem degree_perm {c : Fin n → ι} (σ : Equiv.Perm (Fin n)) (hc : ∀ w, c (σ w) = c w)
    (f : Fin n → Bool) (i : ι) : degree c (fun w => f (σ w)) i = degree c f i := by
  unfold degree fibre
  simp only [Finset.filter_filter]
  apply Finset.card_bij (fun w _ => σ w)
  · intro w hw
    simpa only [Finset.mem_filter, Finset.mem_univ, hc] using hw
  · exact fun _ _ _ _ h => σ.injective h
  · intro w hw
    refine ⟨σ.symm w, ?_, σ.apply_symm_apply w⟩
    have h : c (σ.symm w) = c w := (hc _).symm.trans (congrArg c (σ.apply_symm_apply w))
    simpa only [Finset.mem_filter, Finset.mem_univ, h, σ.apply_symm_apply] using hw

def row (c : Fin n → ι) (v : Fin n) (k : ι → ℕ) :=
  prefixRow (mark c v) (fun j => if j.2 then 0 else k j.1)

def child (c : Fin n → ι) (v : Fin n) (k : ι → ℕ) (w : Fin n) :=
  (mark c v w, row c v k w)

theorem split_degree (c : Fin n → ι) (v : Fin n) (k : ι → ℕ) (f : Fin n → Bool)
    (i : ι × Bool) :
    degree (child c v k) f (i,true) + degree (child c v k) f (i,false) =
      degree (mark c v) f i := by
  have aux := Finset.card_filter_add_card_filter_not
    (s := (fibre (mark c v) i).filter (fun w => f w = true)) (fun w => row c v k w = true)
  simpa only [degree, fibre, child, Finset.filter_filter, Prod.mk.injEq, Bool.not_eq_true,
    and_assoc, and_left_comm, and_comm] using aux

variable {q : QModel} {A : Fin 25 → Fin 25 → ℤ}
    {α : Fin q.m ≃ {u // u ∈ lowVertices A}}
    {β : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}

def adj (A : Fin 25 → Fin 25 → ℤ) (b : Fin n ≃ {u // u ∈ Finset.univ \ lowVertices A})
    (v w : Fin n) := decide (A (b v).1 (b w).1 = 1)

structure State (q : QModel) (A : Fin 25 → Fin 25 → ℤ)
    (α : Fin q.m ≃ {u // u ∈ lowVertices A})
    (β : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A})
    (c : Fin q.n → ι) (locked : Finset (Fin q.n)) : Prop where
  model : RealizedQuot q A α β
  label : ∀ z w, c z = c w → q.M.getD z.val 0 = q.M.getD w.val 0
  point : ∀ z ∈ locked, ∀ w, c w = c z → w = z
  fixedRow : ∀ z ∈ locked, ∀ w u, c w = c u → adj A β z w = adj A β z u

/-- No graph automorphism is required. The new labelling describes the
same graph, fixes all previous rows, and preserves their entire cell data. -/
theorem advance {c : Fin q.n → ι} {locked : Finset (Fin q.n)}
    (h : State q A α β c locked) (v : Fin q.n) :
    let k := degree c (adj A β v)
    ∃ σ : Equiv.Perm (Fin q.n),
      State q A α (σ.trans β) (child c v k) (insert v locked) ∧
      (∀ w, c (σ w) = c w) ∧ σ v = v ∧
      (∀ w, adj A (σ.trans β) v w = row c v k w) ∧
      (∀ z ∈ locked, ∀ w, adj A (σ.trans β) z w = adj A β z w) ∧
      (∀ w, degree c (adj A (σ.trans β) w) = degree c (adj A β (σ w))) := by
  intro k
  obtain ⟨σ,piv,hc,hs⟩ := canonical c v (adj A β v)
  have hz : adj A β v v = false := by simp [adj,h.model.hA.loopless]
  rw [degree_mark _ _ _ hz] at hs
  have now (w) : adj A (σ.trans β) v w = row c v k w := by
    change adj A β (σ v) (σ w) = _
    rw [piv]
    exact hs w
  have old (z) (m : z ∈ locked) (w) : adj A (σ.trans β) z w = adj A β z w := by
    change adj A β (σ z) (σ w) = _
    rw [h.point z m _ (hc z)]
    exact h.fixedRow z m _ _ (hc w)
  refine ⟨σ,?_,hc,piv,now,old,fun w => funext (degree_perm σ hc (adj A β (σ w)))⟩
  have back {w u} (e : child c v k w = child c v k u) : c w = c u :=
    congrArg (fun a => a.1.1) e
  refine ⟨?_,fun w u e => h.label w u (back e),?_,?_⟩
  · have a := h.model
    refine ⟨a.hm_bounds,a.hKlen,a.hMlen,a.hA,a.hdeg,a.hK_spec,?_⟩
    intro i w
    simpa only [Equiv.trans_apply,h.label (σ w) w (hc w)] using a.hM_spec i (σ w)
  · intro z m w e
    rcases Finset.mem_insert.mp m with rfl|m
    · simpa [child,mark] using congrArg (fun a => a.1.2) e
    · exact h.point z m w (back e)
  · intro z m w u e
    rcases Finset.mem_insert.mp m with rfl|m
    · rw [now,now]
      exact congrArg Prod.snd e
    · rw [old z m,old z m]
      exact h.fixedRow z m w u (back e)

#print axioms advance

#print axioms canonical
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Refine
