module

public import LeapsInBounds.Proofs.SevenLowMatrixCounts
public import LeapsInBounds.Proofs.LabelFiberTransport

@[expose] public section

/-!
# Numbering the actual seven low vertices

The unique internal-degree-four vertex receives number 6, its four low
neighbours receive 0--3, and the other two low vertices receive 4--5.
The bijection is constructed by the existing equal-fibre theorem, rather
than by choosing and extending seven individual vertices.
-/

namespace LeapsInBounds.Proofs.SevenLowNormalize

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.SevenLowMatrixCounts
open LeapsInBounds.Proofs.LabelFiberTransport
open scoped BigOperators

def slotTag (i : Fin 7) : Fin 3 :=
  if i = 6 then 2 else if i.val < 4 then 0 else 1

def vertexTag (A : Fin 25 → Fin 25 → ℤ) (r u : Fin 25) : Fin 3 :=
  if u = r then 2 else if A r u = 1 then 0 else 1

variable {A : Fin 25 → Fin 25 → ℤ}

theorem vertexTag_zero (h : Avoiding 2 9 A) (r u : Fin 25) :
    vertexTag A r u = 0 ↔ A r u = 1 := by
  by_cases he : u = r
  · subst u
    simp [vertexTag, h.loopless]
  · by_cases hr : A r u = 1 <;> simp [vertexTag, he, hr]

theorem vertexTag_two (r u : Fin 25) :
    vertexTag A r u = 2 ↔ u = r := by
  by_cases he : u = r
  · simp [vertexTag, he]
  · by_cases hr : A r u = 1 <;> simp [vertexTag, he, hr]

theorem slotTag_zero (i : Fin 7) : slotTag i = 0 ↔ i.val < 4 := by
  fin_cases i <;> decide

theorem slotTag_two (i : Fin 7) : slotTag i = 2 ↔ i = 6 := by
  fin_cases i <;> decide

/-- The three fibres have sizes four, two and one, exactly as the slots do. -/
theorem tag_fiber_counts (h : Avoiding 2 9 A)
    (count : (lowVertices A).card = 7)
    {r : Fin 25} (hr : r ∈ lowVertices A) (hr4 : lowInc A r = 4) :
    ∀ t : Fin 3,
      ((Finset.univ : Finset (Fin 7)).filter (fun i => slotTag i = t)).card =
      ((lowVertices A).filter (fun u => vertexTag A r u = t)).card := by
  classical
  let ns := (lowVertices A).filter (fun u => A r u = 1)
  have hn : ns.card = 4 := by
    change ((lowVertices A).filter (fun u => A r u = 1)).card = 4
    rw [low_neighbor_card h r, hr4]
    decide
  have hnr : r ∉ ns := by simp [ns, h.loopless]
  have hs : insert r ns ⊆ lowVertices A := by
    intro u hu
    rcases Finset.mem_insert.mp hu with he | he
    · simpa [he] using hr
    · exact (Finset.mem_filter.mp he).1
  have he0 : (lowVertices A).filter (fun u => vertexTag A r u = 0) = ns := by
    ext u
    simp [ns, vertexTag_zero h]
  have he2 : (lowVertices A).filter (fun u => vertexTag A r u = 2) = {r} := by
    ext u
    simp only [Finset.mem_filter, vertexTag_two, Finset.mem_singleton]
    constructor
    · exact And.right
    · intro hu
      exact ⟨by simpa [hu] using hr, hu⟩
  have he1 : (lowVertices A).filter (fun u => vertexTag A r u = 1) =
      lowVertices A \ insert r ns := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, ns]
    by_cases he : u = r
    · subst u
      simp [vertexTag]
    · by_cases ha : A r u = 1 <;> simp [vertexTag, he, ha]
  have hn1 : ((lowVertices A).filter (fun u => vertexTag A r u = 1)).card = 2 := by
    rw [he1, Finset.card_sdiff_of_subset hs, Finset.card_insert_of_notMem hnr,
      hn, count]
  intro t
  fin_cases t
  · change ((Finset.univ : Finset (Fin 7)).filter (fun i => slotTag i = 0)).card =
        ((lowVertices A).filter (fun u => vertexTag A r u = 0)).card
    rw [he0, hn]; decide
  · change ((Finset.univ : Finset (Fin 7)).filter (fun i => slotTag i = 1)).card =
        ((lowVertices A).filter (fun u => vertexTag A r u = 1)).card
    rw [hn1]; decide
  · change ((Finset.univ : Finset (Fin 7)).filter (fun i => slotTag i = 2)).card =
        ((lowVertices A).filter (fun u => vertexTag A r u = 2)).card
    rw [he2]; simp; decide

/-- The actual low vertices, with the distinguished vertex and its neighbours
in the exact slots used by SevenLowCodes. -/
structure LowLabeling (A : Fin 25 → Fin 25 → ℤ) where
  e : Fin 7 ≃ {u // u ∈ lowVertices A}
  root_degree : lowInc A (e 6).1 = 4
  ordinary_degree : ∀ i : Fin 7, i ≠ 6 → lowInc A (e i).1 = 3
  root_adj : ∀ i : Fin 7, A (e 6).1 (e i).1 = if i.val < 4 then 1 else 0

/-- Construct the required numbering of a real 109-edge graph. -/
theorem exists_lowLabeling (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) : Nonempty (LowLabeling A) := by
  classical
  have hc := unique_degree_four_109 h degrees count
  have hn : ((lowVertices A).filter (fun u => lowInc A u = 4)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨r, hmem⟩ := hn
  obtain ⟨hr, hr4⟩ := Finset.mem_filter.mp hmem
  obtain ⟨E, hE⟩ := exists_equiv_of_finset_fiber_counts
    (Finset.univ : Finset (Fin 7)) (lowVertices A) slotTag (vertexTag A r)
    (tag_fiber_counts h count hr hr4)
  let lift : Fin 7 ≃ {i : Fin 7 // i ∈ (Finset.univ : Finset (Fin 7))} :=
    { toFun := fun i => ⟨i, Finset.mem_univ i⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun i => Subtype.ext rfl }
  let e := lift.trans E
  have htag (i : Fin 7) : vertexTag A r (e i).1 = slotTag i := hE (lift i)
  have her : (e 6).1 = r := by
    apply (vertexTag_two r _).mp
    rw [htag]
    decide
  refine ⟨⟨e, ?_, ?_, ?_⟩⟩
  · rw [her]
    exact hr4
  · intro i hi
    rcases low_inc_109_three_or_four h degrees count (e i).1 (e i).2 with h3 | h4
    · exact h3
    · have hunique : ((lowVertices A).filter (fun u => lowInc A u = 4)).card ≤ 1 := by
        omega
      have he : (e i).1 = r := Finset.card_le_one.mp hunique
        (e i).1 (Finset.mem_filter.mpr ⟨(e i).2, h4⟩)
        r (Finset.mem_filter.mpr ⟨hr, hr4⟩)
      have hei : e i = e 6 := Subtype.ext (he.trans her.symm)
      exact (hi (e.injective hei)).elim
  · intro i
    rw [her]
    by_cases hi : i.val < 4
    · rw [if_pos hi]
      apply (vertexTag_zero h r _).mp
      rw [htag]
      exact (slotTag_zero i).mpr hi
    · rw [if_neg hi]
      rcases h.binary r (e i).1 with h0 | h1
      · exact h0
      · have ht : slotTag i = 0 := by
          rw [← htag]
          exact (vertexTag_zero h r _).mpr h1
        exact (hi ((slotTag_zero i).mp ht)).elim

/-- Reindex a sum on the low set via the constructed bijection. -/
theorem sum_low_labeling (l : LowLabeling A) (f : Fin 25 → ℤ) :
    (∑ i : Fin 7, f (l.e i).1) = ∑ u ∈ lowVertices A, f u := by
  calc
    (∑ i : Fin 7, f (l.e i).1) = ∑ u : {u // u ∈ lowVertices A}, f u.1 :=
      Fintype.sum_equiv l.e _ _ (fun _ => rfl)
    _ = ∑ u ∈ lowVertices A, f u :=
      (Finset.sum_subtype (lowVertices A) (fun _ => Iff.rfl) f).symm

/-- The numbered low graph has the internal degree sequence 3^6,4. -/
theorem numbered_low_degree (l : LowLabeling A) (i : Fin 7) :
    (∑ j : Fin 7, A (l.e i).1 (l.e j).1) = if i = 6 then 4 else 3 := by
  rw [sum_low_labeling l]
  change lowInc A (l.e i).1 = _
  by_cases hi : i = 6
  · subst i
    simp [l.root_degree]
  · simp [hi, l.ordinary_degree i hi]

/-- Internal low common-neighbour counts never exceed two. -/
theorem numbered_low_codegree_le (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7)
    (l : LowLabeling A) {i j : Fin 7} (hne : i ≠ j) :
    (∑ k : Fin 7, A (l.e i).1 (l.e k).1 * A (l.e j).1 (l.e k).1) ≤ 2 := by
  rw [sum_low_labeling l (fun k => A (l.e i).1 k * A (l.e j).1 k)]
  have hne' : (l.e i).1 ≠ (l.e j).1 := by
    intro he
    exact hne (l.e.injective (Subtype.ext he))
  have he := low_pair_high_common h degrees count (l.e i).2 (l.e j).2 hne'
  have hnonneg : 0 ≤ ∑ w ∈ highVertices A, A (l.e i).1 w * A (l.e j).1 w := by
    apply Finset.sum_nonneg
    intro w _
    have h1 : 0 ≤ A (l.e i).1 w := by rcases h.binary (l.e i).1 w with h0 | h1 <;> omega
    have h2 : 0 ≤ A (l.e j).1 w := by rcases h.binary (l.e j).1 w with h0 | h1 <;> omega
    exact mul_nonneg h1 h2
  omega

end LeapsInBounds.Proofs.SevenLowNormalize
