module

public import LeapsInBounds.Proofs.BookRamseyMinSevenSets

@[expose] public section

/-!
# Eliminate the blue neighbourhood of a vertex of red degree at most six

If a triangle exists, the two pages of each red spine have disjoint
two-element exterior attachments. A triangle's own three attachments
partition the six exterior positions. The second page of a spine must
therefore have the same attachment as the first, a contradiction.

Otherwise the internal graph is triangle-free. Its minimum degree is
eight, and its independent sets have size at most eight. The two
disjoint eight-element neighbourhoods of a red edge leave two vertices.
Either of those must meet both neighbourhoods, which bounds its degree
by five, a contradiction.
-/

namespace LeapsInBounds.Proofs.BookRamseyMinSeven

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMinSevenSets

variable {A : Mat} {T S : Finset V}

/-- No triangle is possible when all exterior attachments live in six slots. -/
theorem no_triangle (h : Avoiding 2 9 A) (cap : ∀ i, deg A i ≤ 10)
    (ht : 18 ≤ T.card) (hs : S.card ≤ 6)
    (hlocal : ∀ u ∈ T, T.card ≤ (rn A T u).card + 10)
    (hattach : ∀ u ∈ T, en A T u ⊆ S) :
    TriangleFree A T := by
  intro u hu v hv w hw huv huw hvw
  have tri := triangle_tight h ht hlocal hu hv hw huv huw hvw
  have hwu : A w u = 1 := (h.symm w u).trans huw
  have hwv : A w v = 1 := (h.symm w v).trans hvw
  have hvu : A v u = 1 := (h.symm v u).trans huv
  have hcu := triangle_page_exterior_two h cap ht hlocal hv hw hu hvw hvu hwu
  have hcv := triangle_page_exterior_two h cap ht hlocal hu hw hv huw huv hwv
  obtain ⟨q, hq, hqw, huq, hvq⟩ := other_page tri hw huw hvw
  have pair := two_pages_exterior h cap ht hlocal hu hv hw hq huv huw hvw huq hvq (Ne.symm hqw)
  obtain ⟨hcw, hcq, hwq⟩ := pair
  have quv := triangle_tight h ht hlocal hu hv hq huv huq hvq
  have huv0 := tight_red_external_disjoint h huv tri.uv
  have huw0 := tight_red_external_disjoint h huw tri.uw
  have hvw0 := tight_red_external_disjoint h hvw tri.vw
  have huq0 := tight_red_external_disjoint h huq quv.uw
  have hvq0 := tight_red_external_disjoint h hvq quv.vw
  let U := en A T u ∪ en A T v
  have hUc : U.card = 4 := by
    have he := Finset.card_union_add_card_inter (en A T u) (en A T v)
    rw [huv0, Finset.card_empty, hcu, hcv] at he
    change (en A T u ∪ en A T v).card = 4
    omega
  have hUS : U ⊆ S := Finset.union_subset (hattach u hu) (hattach v hv)
  have hsubw : en A T w ⊆ S \ U := by
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨hattach w hw hz, ?_⟩
    intro hzU
    rcases Finset.mem_union.mp hzU with hzU | hzV
    · have he : z ∈ en A T u ∩ en A T w := Finset.mem_inter.mpr ⟨hzU,hz⟩
      rw [huw0] at he
      simp at he
    · have he : z ∈ en A T v ∩ en A T w := Finset.mem_inter.mpr ⟨hzV,hz⟩
      rw [hvw0] at he
      simp at he
  have hsubq : en A T q ⊆ S \ U := by
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨hattach q hq hz, ?_⟩
    intro hzU
    rcases Finset.mem_union.mp hzU with hzU | hzV
    · have he : z ∈ en A T u ∩ en A T q := Finset.mem_inter.mpr ⟨hzU,hz⟩
      rw [huq0] at he
      simp at he
    · have he : z ∈ en A T v ∩ en A T q := Finset.mem_inter.mpr ⟨hzV,hz⟩
      rw [hvq0] at he
      simp at he
  have hcR : (S \ U).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset hUS, hUc]
    omega
  have hew := Finset.eq_of_subset_of_card_le hsubw (by rw [hcw]; exact hcR)
  have heq := Finset.eq_of_subset_of_card_le hsubq (by rw [hcq]; exact hcR)
  have he : en A T w = en A T q := hew.trans heq.symm
  rw [← he, Finset.inter_self] at hwq
  rw [hwq, Finset.card_empty] at hcw
  omega

/-- In a triangle-free induced graph every internal red neighbourhood is independent. -/
theorem neighborhood_independent (h : Avoiding 2 9 A)
    (hf : TriangleFree A T) {u : V} (hu : u ∈ T) :
    Independent A (rn A T u) := by
  intro v hv w hw
  obtain ⟨huv, hvT⟩ := mem_rn.mp hv
  obtain ⟨huw, hwT⟩ := mem_rn.mp hw
  rcases h.binary v w with h0 | h1
  · exact h0
  · exact (hf u hu v hvT w hwT huv huw h1).elim

theorem neighborhoods_disjoint (hf : TriangleFree A T)
    {u v : V} (hu : u ∈ T) (hv : v ∈ T) (huv : A u v = 1) :
    Disjoint (rn A T u) (rn A T v) := by
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨huw, hwT⟩ := mem_rn.mp hw
  exact hf u hu v hv w hwT huv huw (mem_rn.mp hw').1

/-- An external vertex must touch a maximal independent set of size eight. -/
theorem touches_independent (h : Avoiding 2 9 A)
    (hi : ∀ Q : Finset V, Q ⊆ T → Independent A Q → Q.card ≤ 8)
    {Q : Finset V} (hQ : Q ⊆ T) (hind : Independent A Q) (hc : Q.card = 8)
    {z : V} (hz : z ∈ T) (hnz : z ∉ Q) :
    ∃ x ∈ Q, A z x = 1 := by
  by_contra! hall
  have hb (x : V) (hx : x ∈ Q) : A z x = 0 := by
    rcases h.binary z x with h0 | h1
    · exact h0
    · exact (hall x hx h1).elim
  have hins : insert z Q ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hz
    · exact hQ hx
  have hInd : Independent A (insert z Q) := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with hxz | hx
    · rcases Finset.mem_insert.mp hy with hyz | hy
      · rw [hxz, hyz]
        exact h.loopless z
      · rw [hxz]
        exact hb y hy
    · rcases Finset.mem_insert.mp hy with hyz | hy
      · rw [hyz]
        exact (h.symm x z).trans (hb x hx)
      · exact hind x hx y hy
  have hle := hi (insert z Q) hins hInd
  rw [Finset.card_insert_of_notMem hnz, hc] at hle
  omega

/-- Triangle-free T with minimum internal degree eight and independent-set
bound eight is impossible, by an elementary two-neighbourhood count. -/
theorem no_triangle_free (h : Avoiding 2 9 A) (cap : ∀ i, deg A i ≤ 10)
    (ht : 18 ≤ T.card) (hlocal : ∀ u ∈ T, T.card ≤ (rn A T u).card + 10)
    (hf : TriangleFree A T) : False := by
  have hind (Q : Finset V) (hQ : Q ⊆ T) (hi : Independent A Q) : Q.card ≤ 8 :=
    independent_card_le_eight h cap ht hlocal hQ hi
  have hdeg (u : V) (hu : u ∈ T) : (rn A T u).card = 8 := by
    have h1 := hind (rn A T u) (rn_subset u) (neighborhood_independent h hf hu)
    have h2 := hlocal u hu
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have huc := hdeg u hu
  have ht18 : T.card = 18 := by
    have h := hlocal u hu
    omega
  obtain ⟨v, hvN⟩ := Finset.card_pos.mp (show 0 < (rn A T u).card by omega)
  obtain ⟨huv, hv⟩ := mem_rn.mp hvN
  let X := rn A T u
  let Y := rn A T v
  let U := X ∪ Y
  have hX : X.card = 8 := hdeg u hu
  have hY : Y.card = 8 := hdeg v hv
  have hXT : X ⊆ T := rn_subset u
  have hYT : Y ⊆ T := rn_subset v
  have hXY : Disjoint X Y := neighborhoods_disjoint hf hu hv huv
  have hUT : U ⊆ T := Finset.union_subset hXT hYT
  have hUc : U.card = 16 := by
    change (X ∪ Y).card = 16
    rw [Finset.card_union_of_disjoint hXY, hX, hY]
  let D := T \ U
  have hD : D.card = 2 := by
    change (T \ U).card = 2
    rw [Finset.card_sdiff_of_subset hUT, ht18, hUc]
  obtain ⟨z, hzD⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  obtain ⟨hz, hzU⟩ := Finset.mem_sdiff.mp hzD
  have hzX : z ∉ X := fun he => hzU (Finset.mem_union.mpr (Or.inl he))
  have hzY : z ∉ Y := fun he => hzU (Finset.mem_union.mpr (Or.inr he))
  have hXi : Independent A X := neighborhood_independent h hf hu
  have hYi : Independent A Y := neighborhood_independent h hf hv
  obtain ⟨a, haX, hza⟩ := touches_independent h hind hXT hXi hX hz hzX
  obtain ⟨b, hbY, hzb⟩ := touches_independent h hind hYT hYi hY hz hzY
  have ha := hXT haX
  have hb := hYT hbY
  have hNac : (rn A T a).card = 8 := hdeg a ha
  have hNbc : (rn A T b).card = 8 := hdeg b hb
  have ha_sub : rn A T a ⊆ T \ X := by
    intro t ht'
    obtain ⟨hat, htT⟩ := mem_rn.mp ht'
    refine Finset.mem_sdiff.mpr ⟨htT, ?_⟩
    intro htX
    have h0 := hXi a haX t htX
    omega
  have hb_sub : rn A T b ⊆ T \ Y := by
    intro t ht'
    obtain ⟨hbt, htT⟩ := mem_rn.mp ht'
    refine Finset.mem_sdiff.mpr ⟨htT, ?_⟩
    intro htY
    have h0 := hYi b hbY t htY
    omega
  have hnx : (rn A T z ∩ X).card ≤ 2 := by
    have hsub : rn A T z ∩ X ⊆ T \ Y := by
      intro t ht'
      have htX := (Finset.mem_inter.mp ht').2
      refine Finset.mem_sdiff.mpr ⟨hXT htX, ?_⟩
      exact fun htY => Finset.disjoint_left.mp hXY htX htY
    have hd : Disjoint (rn A T b) (rn A T z ∩ X) := by
      apply Finset.disjoint_left.mpr
      intro t ht1 ht2
      exact Finset.disjoint_left.mp
        (neighborhoods_disjoint hf hb hz ((h.symm b z).trans hzb))
        ht1 (Finset.mem_inter.mp ht2).1
    have hcard := Finset.card_le_card (Finset.union_subset hb_sub hsub)
    rw [Finset.card_union_of_disjoint hd, hNbc, Finset.card_sdiff_of_subset hYT,
      ht18, hY] at hcard
    omega
  have hny : (rn A T z ∩ Y).card ≤ 2 := by
    have hsub : rn A T z ∩ Y ⊆ T \ X := by
      intro t ht'
      have htY := (Finset.mem_inter.mp ht').2
      refine Finset.mem_sdiff.mpr ⟨hYT htY, ?_⟩
      exact fun htX => Finset.disjoint_left.mp hXY htX htY
    have hd : Disjoint (rn A T a) (rn A T z ∩ Y) := by
      apply Finset.disjoint_left.mpr
      intro t ht1 ht2
      exact Finset.disjoint_left.mp
        (neighborhoods_disjoint hf ha hz ((h.symm a z).trans hza))
        ht1 (Finset.mem_inter.mp ht2).1
    have hcard := Finset.card_le_card (Finset.union_subset ha_sub hsub)
    rw [Finset.card_union_of_disjoint hd, hNac, Finset.card_sdiff_of_subset hXT,
      ht18, hX] at hcard
    omega
  have hsub : rn A T z ⊆ ((rn A T z ∩ X) ∪ (rn A T z ∩ Y)) ∪ D.erase z := by
    intro t ht'
    have htT := (mem_rn.mp ht').2
    by_cases htX : t ∈ X
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨ht', htX⟩))))
    · by_cases htY : t ∈ Y
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨ht', htY⟩))))
      · have htD : t ∈ D := Finset.mem_sdiff.mpr ⟨htT, fun hh => (Finset.mem_union.mp hh).elim htX htY⟩
        have htne : t ≠ z := by
          intro he
          subst t
          exact rn_not_self h z ht'
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨htne,htD⟩))
  have hc := Finset.card_le_card hsub
  have hc1 := Finset.card_union_le ((rn A T z ∩ X) ∪ (rn A T z ∩ Y)) (D.erase z)
  have hc2 := Finset.card_union_le (rn A T z ∩ X) (rn A T z ∩ Y)
  have hc3 := Finset.card_erase_of_mem hzD
  rw [hD] at hc3
  have hz8 := hdeg z hz
  omega

/-- The root's red and blue neighbourhoods partition its other 24 vertices. -/
theorem root_partition (h : Avoiding 2 9 A) (r : V) :
    (redNeighbors A r).card + (blueNeighbors A r).card = 24 := by
  have hd : Disjoint (redNeighbors A r) (blueNeighbors A r) := by
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    have h1 := mem_redNeighbors.mp hz1
    have h2 := (mem_blueNeighbors.mp hz2).2
    omega
  have he : redNeighbors A r ∪ blueNeighbors A r = (Finset.univ : Finset V).erase r := by
    ext z
    simp only [Finset.mem_union, mem_redNeighbors, mem_blueNeighbors, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro (hr | hb)
      · exact Ne.symm (red_ne h hr)
      · exact Ne.symm hb.1
    · intro hn
      rcases h.binary r z with h0 | h1
      · exact Or.inr ⟨Ne.symm hn, h0⟩
      · exact Or.inl h1
  have hc := Finset.card_union_of_disjoint hd
  rw [he, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    Fintype.card_fin] at hc
  omega

theorem blue_side_local (h : Avoiding 2 9 A) (r : V)
    {u : V} (hu : u ∈ blueNeighbors A r) :
    (blueNeighbors A r).card ≤ (rn A (blueNeighbors A r) u).card + 10 := by
  let T := blueNeighbors A r
  let R := rn A T u
  let B := blueCommon A r u
  have hdis : Disjoint R B := by
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    have h1 := (mem_rn.mp hz1).1
    have h2 := (mem_blueCommon.mp hz2).2.2
    omega
  have he : R ∪ B = T.erase u := by
    ext z
    change z ∈ rn A T u ∪ blueCommon A r u ↔ z ∈ T.erase u
    constructor
    · intro hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨huz, hzT⟩ := mem_rn.mp hz
        exact Finset.mem_erase.mpr ⟨Ne.symm (red_ne h huz),hzT⟩
      · obtain ⟨hrz,huz⟩ := mem_blueCommon.mp hz
        exact Finset.mem_erase.mpr ⟨Ne.symm huz.1, mem_blueNeighbors.mpr hrz⟩
    · intro hz
      obtain ⟨hzn, hzT⟩ := Finset.mem_erase.mp hz
      rcases h.binary u z with h0 | h1
      · exact Finset.mem_union.mpr (Or.inr (mem_blueCommon.mpr ⟨mem_blueNeighbors.mp hzT, Ne.symm hzn,h0⟩))
      · exact Finset.mem_union.mpr (Or.inl (mem_rn.mpr ⟨h1,hzT⟩))
  have hc := Finset.card_union_of_disjoint hdis
  rw [he, Finset.card_erase_of_mem hu] at hc
  have hB := card_blueCommon h r u
  obtain ⟨hru, hru0⟩ := mem_blueNeighbors.mp hu
  have hb := h.blue_cap r u hru hru0
  change (B.card : ℤ) = common (blueAdj A) r u at hB
  change (blueNeighbors A r).card ≤ R.card + 10
  have hT : 0 < (blueNeighbors A r).card := Finset.card_pos.mpr ⟨u, hu⟩
  omega

theorem blue_side_exterior (h : Avoiding 2 9 A) (r : V)
    {u : V} (hu : u ∈ blueNeighbors A r) :
    en A (blueNeighbors A r) u ⊆ redNeighbors A r := by
  intro z hz
  obtain ⟨huz, hzB⟩ := mem_en.mp hz
  have hru := (mem_blueNeighbors.mp hu).2
  have hne : r ≠ z := by
    intro he
    subst z
    rw [h.symm u r, hru] at huz
    omega
  apply mem_redNeighbors.mpr
  rcases h.binary r z with h0 | h1
  · exact (hzB (mem_blueNeighbors.mpr ⟨hne,h0⟩)).elim
  · exact h1

/-- Purely combinatorial replacement for all four minimum-degree sampling cases. -/
theorem minimum_degree_ge_seven_of_cap (A : Mat) (h : Avoiding 2 9 A)
    (cap : ∀ u, deg A u ≤ 10) (r : V) : 7 ≤ deg A r := by
  by_contra! hsmall
  have hp := root_partition h r
  have hd := card_redNeighbors h r
  have ht : 18 ≤ (blueNeighbors A r).card := by omega
  have hs : (redNeighbors A r).card ≤ 6 := by omega
  have hlocal : ∀ u ∈ blueNeighbors A r,
      (blueNeighbors A r).card ≤ (rn A (blueNeighbors A r) u).card + 10 :=
    fun u hu => blue_side_local h r hu
  have hattach : ∀ u ∈ blueNeighbors A r,
      en A (blueNeighbors A r) u ⊆ redNeighbors A r :=
    fun u hu => blue_side_exterior h r hu
  exact no_triangle_free h cap ht hlocal (no_triangle h cap ht hs hlocal hattach)

end LeapsInBounds.Proofs.BookRamseyMinSeven
