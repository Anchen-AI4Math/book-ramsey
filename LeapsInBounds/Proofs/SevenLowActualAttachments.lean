module

public import LeapsInBounds.Proofs.SevenLowCanonical
public import LeapsInBounds.Proofs.SevenLowResidualCover

@[expose] public section

/-!
# The actual graph has one of the nineteen cell numberings

This is the graph-to-attachment part of CellCounts.produce. First count
attachments as finite labels. The degree and common-neighbour equations give
their containment moments. The signed residual cover selects a concrete
cell, and the equal-fibre theorem numbers the high vertices with the precise
cell multiplicities, even when several vertices have identical attachments.
-/

namespace LeapsInBounds.Proofs.SevenLowActualAttachments

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.SevenLowMatrixCounts
open LeapsInBounds.Proofs.SevenLowCanonical
open LeapsInBounds.Proofs.SevenLowArchiveCoverage
open LeapsInBounds.Proofs.SevenLowAttachmentMoments
open LeapsInBounds.Proofs.SevenLowResidualCover
open LeapsInBounds.Proofs.LabelFiberTransport
open scoped BigOperators

variable {A : Fin 25 → Fin 25 → ℤ}

/-- Reindex an integer sum over an explicitly numbered finite set. -/
theorem sum_numbered {n : Nat} (S : Finset (Fin 25))
    (e : Fin n ≃ {v // v ∈ S}) (f : Fin 25 → ℤ) :
    (∑ i : Fin n, f (e i).1) = ∑ v ∈ S, f v := by
  calc
    (∑ i : Fin n, f (e i).1) = ∑ v : {v // v ∈ S}, f v.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ v ∈ S, f v := (Finset.sum_subtype S (fun _ => Iff.rfl) f).symm

def attachment (l : ArchiveLabeling A) (z : Fin 25) : Label :=
  Finset.univ.filter (fun i : Fin 7 => A (l.e i).1 z = 1)

theorem mem_attachment (l : ArchiveLabeling A) (z : Fin 25) (i : Fin 7) :
    i ∈ attachment l z ↔ A (l.e i).1 z = 1 := by
  simp [attachment]

theorem attachment_card_int (h : Avoiding 2 9 A) (l : ArchiveLabeling A)
    (z : Fin 25) : ((attachment l z).card : ℤ) = lowInc A z := by
  have he := binary_sum_eq_card (Finset.univ : Finset (Fin 7))
    (fun i => A (l.e i).1 z) (fun i _ => h.binary (l.e i).1 z)
  change (∑ i : Fin 7, A (l.e i).1 z) = ((attachment l z).card : ℤ) at he
  rw [← he]
  calc
    (∑ i : Fin 7, A (l.e i).1 z) = ∑ i : Fin 7, A z (l.e i).1 := by
      apply Finset.sum_congr rfl
      intro i _
      exact h.symm (l.e i).1 z
    _ = lowInc A z := sum_numbered (lowVertices A) l.e (A z)

theorem attachment_range (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7)
    (l : ArchiveLabeling A) {z : Fin 25} (hz : z ∈ highVertices A) :
    1 ≤ (attachment l z).card ∧ (attachment l z).card ≤ 3 := by
  have hc := attachment_card_int h l z
  have hr := high_inc_109_range h degrees count z hz
  omega

theorem attachment_support (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) (l : ArchiveLabeling A)
    (t : Label) (ht : t.card = 0 ∨ 3 < t.card) :
    fiberCount (highVertices A) (attachment l) t = 0 := by
  unfold fiberCount
  apply Finset.sum_eq_zero
  intro z hz
  have hr := attachment_range h degrees count l hz
  have he : attachment l z ≠ t := by
    intro he
    rw [he] at hr
    omega
  simp [he]

/-- There are two distinct high vertices with triple attachments; their
attachment labels need not be distinct. -/
theorem two_triple_labels (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) (l : ArchiveLabeling A) :
    ∃ x y : Label, x.card = 3 ∧ y.card = 3 ∧
      ∀ t : Label, t.card = 3 →
        fiberCount (highVertices A) (attachment l) t = tripleMass x y t := by
  classical
  let S := (highVertices A).filter (fun z => (attachment l z).card = 3)
  have hS : S = (highVertices A).filter (fun z => lowInc A z = 3) := by
    ext z
    simp only [S, Finset.mem_filter]
    have he := attachment_card_int h l z
    constructor
    · rintro ⟨hz, hc⟩
      exact ⟨hz, by omega⟩
    · rintro ⟨hz, hc⟩
      exact ⟨hz, by omega⟩
  have htwo : S.card = 2 := by
    rw [hS]
    exact (high_attachment_histogram_109 h degrees count).2.2
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp htwo
  have hu : u ∈ S := by rw [he]; simp
  have hv : v ∈ S := by rw [he]; simp
  have hu3 : (attachment l u).card = 3 := (Finset.mem_filter.mp hu).2
  have hv3 : (attachment l v).card = 3 := (Finset.mem_filter.mp hv).2
  refine ⟨attachment l u, attachment l v, hu3, hv3, ?_⟩
  intro t ht
  unfold fiberCount tripleMass
  have hsum : (∑ z ∈ S, if attachment l z = t then (1 : ℤ) else 0) =
      ∑ z ∈ highVertices A, if attachment l z = t then (1 : ℤ) else 0 := by
    apply Finset.sum_subset
    · exact Finset.filter_subset _ _
    · intro z hz hn
      have hne : attachment l z ≠ t := by
        intro he'
        apply hn
        exact Finset.mem_filter.mpr ⟨hz, by rw [he', ht]⟩
      simp [hne]
  rw [← hsum, he, Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
  by_cases h1 : t = attachment l u
  · have hu1 : attachment l u = t := h1.symm
    by_cases h2 : t = attachment l v
    · have hv1 : attachment l v = t := h2.symm
      rw [if_pos hu1, if_pos hv1, if_pos h1, if_pos h2]
    · have hv0 : ¬attachment l v = t := fun e => h2 e.symm
      rw [if_pos hu1, if_neg hv0, if_pos h1, if_neg h2]
  · have hu0 : ¬attachment l u = t := fun e => h1 e.symm
    by_cases h2 : t = attachment l v
    · have hv1 : attachment l v = t := h2.symm
      rw [if_neg hu0, if_pos hv1, if_neg h1, if_pos h2]
    · have hv0 : ¬attachment l v = t := fun e => h2 e.symm
      rw [if_neg hu0, if_neg hv0, if_neg h1, if_neg h2]

private theorem archive_bit_iff (l : ArchiveLabeling A) (i j : Fin 7) :
    archiveAdj l.graph.val i.val j.val = true ↔ A (l.e i).1 (l.e j).1 = 1 := by
  rw [← l.adj i j]
  simp

/-- The target for a singleton subtracts the actual internal low degree. -/
theorem target_single (h : Avoiding 2 9 A) (l : ArchiveLabeling A) (i : Fin 7) :
    target l.graph {i} = 8 - lowInc A (l.e i).1 := by
  have he : ((Finset.univ : Finset (Fin 7)).filter
      (fun j => ∀ q ∈ ({i} : Label), archiveAdj l.graph.val q.val j.val = true)) =
      Finset.univ.filter (fun j : Fin 7 => A (l.e i).1 (l.e j).1 = 1) := by
    ext j
    simp [archive_bit_iff l]
  have hc := binary_sum_eq_card (Finset.univ : Finset (Fin 7))
    (fun j => A (l.e i).1 (l.e j).1) (fun j _ => h.binary (l.e i).1 (l.e j).1)
  have hc' : (((Finset.univ : Finset (Fin 7)).filter
      (fun j => A (l.e i).1 (l.e j).1 = 1)).card : ℤ) =
      lowInc A (l.e i).1 := hc.symm.trans
        (sum_numbered (lowVertices A) l.e (A (l.e i).1))
  unfold target
  rw [he, hc'] <;> simp

/-- The target for a pair subtracts its actual low common neighbours. -/
theorem target_pair (h : Avoiding 2 9 A) (l : ArchiveLabeling A)
    (i j : Fin 7) (hne : i ≠ j) :
    target l.graph {i,j} =
      2 - (∑ v ∈ lowVertices A, A (l.e i).1 v * A (l.e j).1 v) := by
  let f := fun k : Fin 7 => A (l.e i).1 (l.e k).1 * A (l.e j).1 (l.e k).1
  have hf : ∀ k ∈ (Finset.univ : Finset (Fin 7)), f k = 0 ∨ f k = 1 := by
    intro k _
    rcases h.binary (l.e i).1 (l.e k).1 with hi | hi <;>
      rcases h.binary (l.e j).1 (l.e k).1 with hj | hj <;> simp [f, hi, hj]
  have he : ((Finset.univ : Finset (Fin 7)).filter
      (fun k => ∀ q ∈ ({i,j} : Label), archiveAdj l.graph.val q.val k.val = true)) =
      Finset.univ.filter (fun k => f k = 1) := by
    ext k
    rcases h.binary (l.e i).1 (l.e k).1 with hi | hi <;>
      rcases h.binary (l.e j).1 (l.e k).1 with hj | hj <;>
        simp [f, archive_bit_iff l, hi, hj]
  have hc := binary_sum_eq_card (Finset.univ : Finset (Fin 7)) f hf
  have hc' : (((Finset.univ : Finset (Fin 7)).filter (fun k => f k = 1)).card : ℤ) =
      ∑ v ∈ lowVertices A, A (l.e i).1 v * A (l.e j).1 v :=
    hc.symm.trans (sum_numbered (lowVertices A) l.e
      (fun v => A (l.e i).1 v * A (l.e j).1 v))
  have hp : ({i,j} : Label).card = 2 :=
    Finset.card_eq_two.mpr ⟨i, j, hne, rfl⟩
  unfold target
  rw [he, hc', hp] <;> norm_num

/-- Both moment equations come directly from the graph's page-cap identities. -/
theorem attachment_moments (h : Avoiding 2 9 A)
    (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (count : (lowVertices A).card = 7) (l : ArchiveLabeling A)
    (s : Label) (hs : s.card = 1 ∨ s.card = 2) :
    moment (fiberCount (highVertices A) (attachment l)) s = target l.graph s := by
  rcases hs with hs | hs
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
    rw [moment_fiberCount, target_single h l]
    have he : (∑ z ∈ highVertices A, if ({i} : Label) ⊆ attachment l z then (1 : ℤ) else 0) =
        ∑ z ∈ highVertices A, A (l.e i).1 z := by
      apply Finset.sum_congr rfl
      intro z _
      rcases h.binary (l.e i).1 z with h0 | h1
      · simp [Finset.singleton_subset_iff, mem_attachment, h0]
      · simp [Finset.singleton_subset_iff, mem_attachment, h1]
    rw [he]
    have hp := partition_sum A (A (l.e i).1)
    change (∑ z ∈ highVertices A, A (l.e i).1 z) + lowInc A (l.e i).1 =
      deg A (l.e i).1 at hp
    rw [low_degree (l.e i).2] at hp
    omega
  · obtain ⟨i, j, hne, rfl⟩ := Finset.card_eq_two.mp hs
    rw [moment_fiberCount, target_pair h l i j hne]
    have he : (∑ z ∈ highVertices A, if ({i,j} : Label) ⊆ attachment l z then (1 : ℤ) else 0) =
        ∑ z ∈ highVertices A, A (l.e i).1 z * A (l.e j).1 z := by
      apply Finset.sum_congr rfl
      intro z _
      rcases h.binary (l.e i).1 z with hi | hi <;>
        rcases h.binary (l.e j).1 z with hj | hj <;>
          simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_attachment, hi, hj]
    rw [he]
    have hn : (l.e i).1 ≠ (l.e j).1 := fun he' => hne (l.e.injective (Subtype.ext he'))
    exact low_pair_high_common h degrees count (l.e i).2 (l.e j).2 hn

theorem pushLabel_mem {p : List Nat} (hp : p ∈ SevenLowCodes.perms48)
    (s : Label) (i : Fin 7) :
    permEquiv p hp i ∈ pushLabel p s ↔ i ∈ s := by
  unfold pushLabel
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hji⟩
    have he : permEquiv p hp j = permEquiv p hp i := Fin.ext hji
    simpa [((permEquiv p hp).injective he)] using hj
  · intro hi
    exact ⟨i, hi, rfl⟩

theorem pushLabel_injective {p : List Nat} (hp : p ∈ SevenLowCodes.perms48) :
    Function.Injective (pushLabel p) := by
  intro s t he
  ext i
  rw [← pushLabel_mem hp s i, he, pushLabel_mem hp t i]

theorem pushLabel_surjective {p : List Nat} (hp : p ∈ SevenLowCodes.perms48) :
    Function.Surjective (pushLabel p) := by
  intro t
  let P := permEquiv p hp
  let s := Finset.univ.filter (fun i : Fin 7 => P i ∈ t)
  refine ⟨s, ?_⟩
  ext j
  obtain ⟨i, rfl⟩ := P.surjective j
  rw [pushLabel_mem hp s i]
  simp [s]

/-- Low and high vertices in the exact numbering of a certificate cell. -/
structure CellNumbering (A : Fin 25 → Fin 25 → ℤ) where
  k : Nat
  hk : k < 19
  low : Fin 7 ≃ {u // u ∈ lowVertices A}
  high : Fin 18 ≃ {z // z ∈ highVertices A}
  ordinary : ∀ i : Fin 7, i ≠ 6 → lowInc A (low i).1 = 3
  low_adj : ∀ i j : Fin 7,
    decide (A (low i).1 (low j).1 = 1) = cellAdj k i.val j.val
  high_label : ∀ (z : Fin 18) (i : Fin 7),
    A (low i).1 (high z).1 = 1 ↔ i ∈ cellLabelAt k z

/-- Every graph in the 109 branch admits a numbering of an archived cell. -/
theorem exists_cellNumbering (h : Avoiding 2 9 A)
    (h9 : ∀ u, deg A u ≤ 9) (edges : redEdgeCount A = 109) :
    Nonempty (CellNumbering A) := by
  classical
  have degrees := degrees_eight_or_nine h h9
  have count := low_count_109 h degrees edges
  obtain ⟨l⟩ := exists_archiveLabeling h degrees count
  obtain ⟨x, y, hx, hy, htrip⟩ := two_triple_labels h degrees count l
  have hpred := counts_eq_prediction
    (fiberCount (highVertices A) (attachment l)) (target l.graph) x y hx hy
    (attachment_support h degrees count l) htrip (attachment_moments h degrees count l)
  have hnonneg (s : Label) : 0 ≤ prediction (target l.graph) x y s := by
    rw [← hpred]
    exact fiberCount_nonneg _ _ _
  obtain ⟨w, hw, hp, hadj, hcounts⟩ := cover_of_nonnegative l.graph x y hx hy hnonneg
  let P := permEquiv w.perm hp
  let newLabel := fun z => pushLabel w.perm (attachment l z)
  have hfib (t : Label) :
      ((Finset.univ : Finset (Fin 18)).filter (fun z => cellLabelAt w.cell z = t)).card =
      ((highVertices A).filter (fun z => newLabel z = t)).card := by
    obtain ⟨s, rfl⟩ := pushLabel_surjective hp t
    have he : fiberCount (highVertices A) newLabel (pushLabel w.perm s) =
        fiberCount (highVertices A) (attachment l) s := by
      unfold fiberCount
      apply Finset.sum_congr rfl
      intro z _
      have iff' : newLabel z = pushLabel w.perm s ↔ attachment l z = s := by
        change pushLabel w.perm (attachment l z) = pushLabel w.perm s ↔ attachment l z = s
        exact ⟨fun he => pushLabel_injective hp he, congrArg (pushLabel w.perm)⟩
      simp only [iff']
    rw [hpred, hcounts] at he
    change fiberCount (highVertices A) newLabel (pushLabel w.perm s) =
      fiberCount (Finset.univ : Finset (Fin 18)) (cellLabelAt w.cell) (pushLabel w.perm s) at he
    rw [fiberCount_card, fiberCount_card] at he
    omega
  obtain ⟨E, hE⟩ := exists_equiv_of_finset_fiber_counts
    (Finset.univ : Finset (Fin 18)) (highVertices A) (cellLabelAt w.cell) newLabel hfib
  let lift : Fin 18 ≃ {z : Fin 18 // z ∈ (Finset.univ : Finset (Fin 18))} :=
    { toFun := fun i => ⟨i, Finset.mem_univ i⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun i => Subtype.ext rfl }
  let L := P.symm.trans l.e
  let H := lift.trans E
  have hlabel (z : Fin 18) : newLabel (H z).1 = cellLabelAt w.cell z := hE (lift z)
  have hroot : P 6 = 6 := permEquiv_root _ _
  refine ⟨⟨w.cell, hw, L, H, ?_, ?_, ?_⟩⟩
  · intro i hi
    change lowInc A (l.e (P.symm i)).1 = 3
    apply l.ordinary_degree
    intro he
    apply hi
    have hh := congrArg P he
    simpa [hroot] using hh
  · intro i j
    change decide (A (l.e (P.symm i)).1 (l.e (P.symm j)).1 = 1) =
      cellAdj w.cell i.val j.val
    have he := hadj (P.symm i) (P.symm j)
    change archiveAdj l.graph.val (P.symm i).val (P.symm j).val =
      cellAdj w.cell (P (P.symm i)).val (P (P.symm j)).val at he
    simpa using (l.adj (P.symm i) (P.symm j)).trans he
  · intro z i
    rw [← hlabel]
    change A (l.e (P.symm i)).1 (H z).1 = 1 ↔
      i ∈ pushLabel w.perm (attachment l (H z).1)
    rw [← mem_attachment l (H z).1 (P.symm i)]
    have he := pushLabel_mem hp (attachment l (H z).1) (P.symm i)
    change P (P.symm i) ∈ pushLabel w.perm (attachment l (H z).1) ↔
      P.symm i ∈ attachment l (H z).1 at he
    simpa using he.symm

end LeapsInBounds.Proofs.SevenLowActualAttachments
