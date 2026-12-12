module

public import LeapsInBounds.Proofs.BookRamseyPaperCounts

@[expose] public section

/-!
# A small-neighbourhood proof of the minimum degree seven reduction

For a putative (3,10)-colouring on 25 vertices of maximum red degree ten,
the blue neighbourhood T of a vertex of red degree at most six has
at least eighteen vertices. Each vertex of T has at least |T|-10 red
neighbours in T.

The following modules work with arbitrary T satisfying that condition.
No sampling certificate, solver, or reflection axiom is used.
-/

namespace LeapsInBounds.Proofs.BookRamseyMinSevenSets

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyPaperCounts

abbrev V := Fin 25
abbrev Mat := V → V → ℤ

def rn (A : Mat) (T : Finset V) (u : V) : Finset V := redNeighbors A u ∩ T
def en (A : Mat) (T : Finset V) (u : V) : Finset V := redNeighbors A u \ T

def Independent (A : Mat) (Q : Finset V) : Prop :=
  ∀ u ∈ Q, ∀ v ∈ Q, A u v = 0

def TriangleFree (A : Mat) (T : Finset V) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, A u v = 1 → A u w = 1 → A v w = 1 → False

variable {A : Mat} {T : Finset V}

@[simp] theorem mem_rn {u z : V} :
    z ∈ rn A T u ↔ A u z = 1 ∧ z ∈ T := by
  simp [rn]

@[simp] theorem mem_en {u z : V} :
    z ∈ en A T u ↔ A u z = 1 ∧ z ∉ T := by
  simp [en]

theorem rn_subset (u : V) : rn A T u ⊆ T := by
  intro z hz
  exact (mem_rn.mp hz).2

theorem rn_not_self (h : Avoiding 2 9 A) (u : V) : u ∉ rn A T u := by
  simp [h.loopless]

theorem degree_split (u : V) :
    (rn A T u).card + (en A T u).card = (redNeighbors A u).card := by
  exact Finset.card_inter_add_card_sdiff _ _

theorem internal_card_le_ten (h : Avoiding 2 9 A)
    (cap : ∀ i, deg A i ≤ 10) (u : V) : (rn A T u).card ≤ 10 := by
  have he := degree_split (A := A) (T := T) u
  have hd := card_redNeighbors h u
  have hc := cap u
  omega

theorem external_card_bound (h : Avoiding 2 9 A) (cap : ∀ i, deg A i ≤ 10)
    (hlocal : ∀ u ∈ T, T.card ≤ (rn A T u).card + 10)
    {u : V} (hu : u ∈ T) : (en A T u).card + T.card ≤ 20 := by
  have hs := degree_split (A := A) (T := T) u
  have hd := card_redNeighbors h u
  have hc := cap u
  have hl := hlocal u hu
  omega

theorem common_split (u v : V) :
    (rn A T u ∩ rn A T v).card + (en A T u ∩ en A T v).card =
      (redCommon A u v).card := by
  have hr : rn A T u ∩ rn A T v = redCommon A u v ∩ T := by
    ext z
    simp only [Finset.mem_inter, mem_rn, mem_redCommon]
    tauto
  have he : en A T u ∩ en A T v = redCommon A u v \ T := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_sdiff, mem_en, mem_redCommon]
    tauto
  rw [hr, he]
  exact Finset.card_inter_add_card_sdiff _ _

theorem internal_common_le_two (h : Avoiding 2 9 A) {u v : V} (huv : A u v = 1) :
    (rn A T u ∩ rn A T v).card ≤ 2 := by
  have hs := common_split (A := A) (T := T) u v
  have hc := card_redCommon h u v
  have hb := h.red_cap u v huv
  omega

theorem tight_red_external_disjoint (h : Avoiding 2 9 A)
    {u v : V} (huv : A u v = 1) (hc : (rn A T u ∩ rn A T v).card = 2) :
    en A T u ∩ en A T v = ∅ := by
  have hs := common_split (A := A) (T := T) u v
  have he := card_redCommon h u v
  have hb := h.red_cap u v huv
  apply Finset.card_eq_zero.mp
  omega

/-- On a blue pair, the union of the two full red neighbourhoods has size at least 14. -/
theorem blue_union_lower (h : Avoiding 2 9 A) {u v : V}
    (hne : u ≠ v) (hb : A u v = 0) :
    14 ≤ (redNeighbors A u ∪ redNeighbors A v).card := by
  have hc := card_redCommon h u v
  have hu := card_redNeighbors h u
  have hv := card_redNeighbors h v
  have he := Finset.card_union_add_card_inter (redNeighbors A u) (redNeighbors A v)
  change ((redNeighbors A u ∩ redNeighbors A v).card : ℤ) = common A u v at hc
  have hcap := blue_pair_capacity h u v hne hb
  omega

/-- Every independent subset of a large T has size at most eight.

The union of the red neighbourhoods of two of its vertices avoids Q,
and the exterior parts have size at most 20-|T| each. -/
theorem independent_card_le_eight (h : Avoiding 2 9 A)
    (cap : ∀ i, deg A i ≤ 10) (ht : 18 ≤ T.card)
    (hlocal : ∀ u ∈ T, T.card ≤ (rn A T u).card + 10)
    {Q : Finset V} (hQ : Q ⊆ T) (hind : Independent A Q) :
    Q.card ≤ 8 := by
  by_contra! hn
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < Q.card by omega)
  have hlow := blue_union_lower h huv (hind u hu v hv)
  have heu := external_card_bound h cap hlocal (hQ hu)
  have hev := external_card_bound h cap hlocal (hQ hv)
  have hsub : redNeighbors A u ∪ redNeighbors A v ⊆
      (T \ Q) ∪ (en A T u ∪ en A T v) := by
    intro z hz
    simp only [Finset.mem_union, mem_redNeighbors] at hz
    have hnot : z ∉ Q := by
      intro hzQ
      rcases hz with hh | hh
      · have hz0 := hind u hu z hzQ
        omega
      · have hz0 := hind v hv z hzQ
        omega
    simp only [Finset.mem_union, Finset.mem_sdiff, mem_en]
    by_cases hzT : z ∈ T
    · exact Or.inl ⟨hzT, hnot⟩
    · rcases hz with hh | hh
      · exact Or.inr (Or.inl ⟨hh, hzT⟩)
      · exact Or.inr (Or.inr ⟨hh, hzT⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (T \ Q) (en A T u ∪ en A T v)
  have h3 := Finset.card_union_le (en A T u) (en A T v)
  rw [Finset.card_sdiff_of_subset hQ] at h2
  have h4 := Finset.card_le_card hQ
  omega

/-- Inclusion-exclusion for three finite sets, with only nonnegative cardinalities. -/
theorem three_set_card (X Y Z : Finset V) :
    X.card + Y.card + Z.card + ((X ∩ Y) ∩ Z).card =
      ((X ∪ Y) ∪ Z).card + (X ∩ Y).card + (X ∩ Z).card + (Y ∩ Z).card := by
  have h1 := Finset.card_union_add_card_inter X Y
  have h2 := Finset.card_union_add_card_inter (X ∪ Y) Z
  have h3 := Finset.card_union_add_card_inter (X ∩ Z) (Y ∩ Z)
  have he : (X ∩ Z) ∩ (Y ∩ Z) = (X ∩ Y) ∩ Z := by
    ext z
    simp only [Finset.mem_inter]
    tauto
  rw [he] at h3
  rw [Finset.union_inter_distrib_right] at h2
  omega

structure TightTriangle (A : Mat) (T : Finset V) (u v w : V) : Prop where
  size : T.card = 18
  du : (rn A T u).card = 8
  dv : (rn A T v).card = 8
  dw : (rn A T w).card = 8
  uv : (rn A T u ∩ rn A T v).card = 2
  uw : (rn A T u ∩ rn A T w).card = 2
  vw : (rn A T v ∩ rn A T w).card = 2
  no_triple : (rn A T u ∩ rn A T v) ∩ rn A T w = ∅

/-- A red triangle in T forces equality in the union bound. -/
theorem triangle_tight (h : Avoiding 2 9 A) (ht : 18 ≤ T.card)
    (hlocal : ∀ u ∈ T, T.card ≤ (rn A T u).card + 10)
    {u v w : V} (hu : u ∈ T) (hv : v ∈ T) (hw : w ∈ T)
    (huv : A u v = 1) (huw : A u w = 1) (hvw : A v w = 1) :
    TightTriangle A T u v w := by
  have h1 := hlocal u hu
  have h2 := hlocal v hv
  have h3 := hlocal w hw
  have h4 := internal_common_le_two (T := T) h huv
  have h5 := internal_common_le_two (T := T) h huw
  have h6 := internal_common_le_two (T := T) h hvw
  have h7 := three_set_card (rn A T u) (rn A T v) (rn A T w)
  have hsub : (rn A T u ∪ rn A T v) ∪ rn A T w ⊆ T := by
    intro z hz
    simp only [Finset.mem_union] at hz
    rcases hz with (hz | hz) | hz <;> exact (mem_rn.mp hz).2
  have h8 := Finset.card_le_card hsub
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Finset.card_eq_zero.mp ?_⟩ <;> omega

/-- An edge of a tight triangle has a second page inside T. -/
theorem other_page {u v w : V} (htri : TightTriangle A T u v w)
    (hw : w ∈ T) (huw : A u w = 1) (hvw : A v w = 1) :
    ∃ q ∈ T, q ≠ w ∧ A u q = 1 ∧ A v q = 1 := by
  have hmem : w ∈ rn A T u ∩ rn A T v := by simp [huw, hvw, hw]
  have hc := Finset.card_erase_of_mem hmem
  rw [htri.uv] at hc
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < ((rn A T u ∩ rn A T v).erase w).card by omega)
  have hne := (Finset.mem_erase.mp hq).1
  have hq' := Finset.mem_inter.mp (Finset.mem_erase.mp hq).2
  exact ⟨q, (mem_rn.mp hq'.1).2, hne, (mem_rn.mp hq'.1).1, (mem_rn.mp hq'.2).1⟩

/-- A page of a tight triangle is adjacent to all four vertices outside the
union of its spine's two internal neighbourhoods. -/
theorem tight_page_outside {u v w : V} (htri : TightTriangle A T u v w) :
    T \ (rn A T u ∪ rn A T v) ⊆ rn A T w := by
  let U := rn A T u ∪ rn A T v
  have hU := Finset.card_union_add_card_inter (rn A T u) (rn A T v)
  rw [htri.du, htri.dv, htri.uv] at hU
  have hcU : U.card = 14 := by
    change (rn A T u ∪ rn A T v).card = 14
    omega
  have hsubU : U ⊆ T := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz <;> exact (mem_rn.mp hz).2
  have hcD : (T \ U).card = 4 := by
    rw [Finset.card_sdiff_of_subset hsubU, htri.size, hcU]
  have hi : (rn A T w ∩ rn A T u) ∩ (rn A T w ∩ rn A T v) = ∅ := by
    have he : (rn A T w ∩ rn A T u) ∩ (rn A T w ∩ rn A T v) =
        (rn A T u ∩ rn A T v) ∩ rn A T w := by
      ext z
      simp only [Finset.mem_inter]
      tauto
    rw [he, htri.no_triple]
  have hcu : (rn A T w ∩ rn A T u).card = 2 := by
    rw [Finset.inter_comm]
    exact htri.uw
  have hcv : (rn A T w ∩ rn A T v).card = 2 := by
    rw [Finset.inter_comm]
    exact htri.vw
  have hsum := Finset.card_union_add_card_inter (rn A T w ∩ rn A T u) (rn A T w ∩ rn A T v)
  rw [hi, Finset.card_empty, hcu, hcv] at hsum
  have hcI : (rn A T w ∩ U).card = 4 := by
    dsimp [U]
    rw [Finset.inter_union_distrib_left]
    omega
  have hsplit := Finset.card_sdiff_add_card_inter (rn A T w) U
  have hdiff : (rn A T w \ U).card = 4 := by rw [hcI, htri.dw] at hsplit; omega
  have hsub : rn A T w \ U ⊆ T \ U := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨(mem_rn.mp hz1).2, hz2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcD, hdiff])
  intro z hz
  rw [← heq] at hz
  exact (Finset.mem_sdiff.mp hz).1

/-- Two pages of an internal red spine have six common internal neighbours.
Consequently both have full degree ten, two exterior neighbours, and
disjoint exterior attachments. -/
theorem two_pages_exterior (h : Avoiding 2 9 A)
    (cap : ∀ i, deg A i ≤ 10) (ht : 18 ≤ T.card)
    (hlocal : ∀ u ∈ T, T.card ≤ (rn A T u).card + 10)
    {u v x y : V} (hu : u ∈ T) (hv : v ∈ T) (hx : x ∈ T) (hy : y ∈ T)
    (huv : A u v = 1) (hux : A u x = 1) (hvx : A v x = 1)
    (huy : A u y = 1) (hvy : A v y = 1) (hxy : x ≠ y) :
    (en A T x).card = 2 ∧ (en A T y).card = 2 ∧
      en A T x ∩ en A T y = ∅ := by
  have tx := triangle_tight h ht hlocal hu hv hx huv hux hvx
  have ty := triangle_tight h ht hlocal hu hv hy huv huy hvy
  have hblue : A x y = 0 := by
    rcases h.binary x y with h0 | h1
    · exact h0
    · have he : y ∈ (rn A T u ∩ rn A T v) ∩ rn A T x := by simp [huy, hvy, h1, hy]
      rw [tx.no_triple] at he
      simp at he
  let U := rn A T u ∪ rn A T v
  let D := T \ U
  let P : Finset V := {u, v}
  have hU := Finset.card_union_add_card_inter (rn A T u) (rn A T v)
  rw [tx.du, tx.dv, tx.uv] at hU
  have hcU : U.card = 14 := by dsimp only [U]; omega
  have hUT : U ⊆ T := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz <;> exact (mem_rn.mp hz).2
  have hcD : D.card = 4 := by
    dsimp [D]
    rw [Finset.card_sdiff_of_subset hUT, tx.size, hcU]
  have hcP : P.card = 2 := Finset.card_pair (red_ne h huv)
  have hPsub : P ⊆ U := by
    intro z hz
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzu | hzv
    · rw [hzu]
      apply Finset.mem_union.mpr
      right
      exact mem_rn.mpr ⟨(h.symm v u).trans huv, hu⟩
    · rw [hzv]
      apply Finset.mem_union.mpr
      left
      exact mem_rn.mpr ⟨huv, hv⟩
  have hd : Disjoint P D := Finset.disjoint_left.mpr (by
    intro z hz hzD
    exact (Finset.mem_sdiff.mp hzD).2 (hPsub hz))
  have hcPD : (P ∪ D).card = 6 := by
    rw [Finset.card_union_of_disjoint hd, hcP, hcD]
  have hsub : P ∪ D ⊆ rn A T x ∩ rn A T y := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzP | hzD
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hzP
      rcases hzP with hzu | hzv
      · rw [hzu]
        exact Finset.mem_inter.mpr
          ⟨mem_rn.mpr ⟨(h.symm x u).trans hux, hu⟩, mem_rn.mpr ⟨(h.symm y u).trans huy, hu⟩⟩
      · rw [hzv]
        exact Finset.mem_inter.mpr
          ⟨mem_rn.mpr ⟨(h.symm x v).trans hvx, hv⟩, mem_rn.mpr ⟨(h.symm y v).trans hvy, hv⟩⟩
    · exact Finset.mem_inter.mpr ⟨tight_page_outside tx hzD, tight_page_outside ty hzD⟩
  have hlow := Finset.card_le_card hsub
  rw [hcPD] at hlow
  have hs := common_split (A := A) (T := T) x y
  have hcommon := card_redCommon h x y
  have hupper := blue_pair_capacity h x y hxy hblue
  have hdx := card_redNeighbors h x
  have hdy := card_redNeighbors h y
  have hmx := cap x
  have hmy := cap y
  have hsplitx := degree_split (A := A) (T := T) x
  have hsplity := degree_split (A := A) (T := T) y
  have hx8 := tx.dw
  have hy8 := ty.dw
  refine ⟨?_, ?_, Finset.card_eq_zero.mp ?_⟩ <;> omega

/-- Each vertex of a tight triangle has an exterior attachment of size two. -/
theorem triangle_page_exterior_two (h : Avoiding 2 9 A)
    (cap : ∀ i, deg A i ≤ 10) (ht : 18 ≤ T.card)
    (hlocal : ∀ u ∈ T, T.card ≤ (rn A T u).card + 10)
    {u v w : V} (hu : u ∈ T) (hv : v ∈ T) (hw : w ∈ T)
    (huv : A u v = 1) (huw : A u w = 1) (hvw : A v w = 1) :
    (en A T w).card = 2 := by
  have ht' := triangle_tight h ht hlocal hu hv hw huv huw hvw
  obtain ⟨q, hq, hn, huq, hvq⟩ := other_page ht' hw huw hvw
  exact (two_pages_exterior h cap ht hlocal hu hv hw hq huv huw hvw huq hvq (Ne.symm hn)).1

end LeapsInBounds.Proofs.BookRamseyMinSevenSets
