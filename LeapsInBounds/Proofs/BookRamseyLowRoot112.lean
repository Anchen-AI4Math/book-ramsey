module

public import LeapsInBounds.Proofs.BookRamseyMaxNine
public import LeapsInBounds.Proofs.BookRamseyProfileCoverage
public import LeapsInBounds.Proofs.BookRamseyDegreeTenCycles

@[expose] public section

/-! The unique low root is not a maximum-degree vertex. Only the partition
and its colours are needed for the local row identities. -/
namespace LeapsInBounds.Proofs.BookRamseyOneLow112

open scoped BigOperators
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyPaperCounts
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyProfileTransport
open LeapsInBounds.Proofs.BookRamseyProfileCoverage
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycles

/-! ## Local arithmetic & bijection helpers -/
theorem sum_filter_one_eq_card {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, f x = 0 ∨ f x = 1) :
    (∑ x ∈ s, f x) = ((s.filter (fun x => f x = 1)).card : ℤ) := by
  have hterm : ∀ x ∈ s, f x = if f x = 1 then (1 : ℤ) else 0 := by
    intro x hx; rcases hf x hx with h0 | h0 <;> simp [h0]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  simp

/-! ## Unique degree-8 vertex setup and degree invariants -/

theorem low_count_112 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (degrees : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 112) : (lowVertices A).card = 1 := by
  have total := degree_sum_low_count degrees
  have handshake := degree_sum_eq_twice_edges h
  rw [edges] at handshake
  omega

structure RootPartition (A : Fin 25 → Fin 25 → ℤ) (v : Fin 25) (S T : Finset (Fin 25)) :
    Prop where
  red_in_S : ∀ x ∈ S, A v x = 1
  blue_in_T : ∀ z ∈ T, A v z = 0
  v_not_in_S : v ∉ S
  v_not_in_T : v ∉ T
  disjoint : Disjoint S T
  cover : insert v (S ∪ T) = Finset.univ
theorem unique_low_setup_112 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (cap : ∀ u, deg A u ≤ 9) (edges : redEdgeCount A = 112) :
    ∃ r : Fin 25,
      let S := redNeighbors A r
      let T := Finset.univ \ insert r S
      RootPartition A r S T ∧
        S.card = 8 ∧ T.card = 16 ∧ deg A r = 8 ∧
        (∀ u, u ≠ r → deg A u = 9) ∧
        rowDeficit 2 9 A r = 0 := by
  have degrees := degrees_eight_or_nine h cap
  have hcard1 := low_count_112 h degrees edges
  obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp (by omega : 0 < (lowVertices A).card)
  have hlow_eq : lowVertices A = {r} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hr_mem, fun u hu => by
    have hsub : {r, u} ⊆ lowVertices A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    by_contra hne
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hne), hcard1] at this
    omega⟩
  have hr_deg : deg A r = 8 := (Finset.mem_filter.mp hr_mem).2
  have hu_deg : ∀ u, u ≠ r → deg A u = 9 := by
    intro u hne
    rcases degrees u with h8 | h9
    · have hu_mem : u ∈ lowVertices A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, h8⟩
      rw [hlow_eq, Finset.mem_singleton] at hu_mem
      exact absurd hu_mem hne
    · exact h9
  have hr_row : rowDeficit 2 9 A r = 0 := by
    have hlowInc : lowInc A r = 0 := by
      unfold lowInc
      rw [hlow_eq, Finset.sum_singleton, h.loopless]
    rw [low_row_deficit degrees r hr_mem, hcard1, hlowInc]
    norm_num
  let S := redNeighbors A r
  let T := Finset.univ \ insert r S
  have hScard : S.card = 8 := by
    have hc := card_redNeighbors h r
    dsimp [S]; omega
  have hrS : r ∉ S := by
    intro hm
    have h0 := mem_redNeighbors.mp hm
    rw [h.loopless r] at h0; omega
  have hroot : RootPartition A r S T := by
    refine ⟨?_, ?_, hrS, ?_, ?_, ?_⟩
    · intro x hx; exact mem_redNeighbors.mp hx
    · intro z hz
      simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and] at hz
      have hzS : z ∉ S := fun hm => hz (Or.inr hm)
      rcases h.binary r z with h0 | h1
      · exact h0
      · exact absurd (mem_redNeighbors.mpr h1) hzS
    · simp [T]
    · rw [Finset.disjoint_left]
      intro x hxS hxT
      simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and] at hxT
      exact hxT (Or.inr hxS)
    · ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hx : x = r
      · exact Or.inl hx
      · by_cases hxS : x ∈ S
        · exact Or.inr (Or.inl hxS)
        · exact Or.inr (Or.inr (by simp [T, hx, hxS]))
  have hTcard : T.card = 16 := by
    have h1 := card_T hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
    have hc : (S.card : ℤ) = 8 := by exact_mod_cast hScard
    omega
  exact ⟨r, hroot, hScard, hTcard, hr_deg, hu_deg, hr_row⟩

theorem S_and_T_degrees_112 {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25}
    {S T : Finset (Fin 25)} (h : Avoiding 2 9 A) (hroot : RootPartition A r S T)
    (hr_deg : deg A r = 8) (hu_deg : ∀ u, u ≠ r → deg A u = 9)
    (hr_row : rowDeficit 2 9 A r = 0) :
    (∀ s ∈ S, (∑ u ∈ S, A s u) = 2 ∧ ((extNbrs A T s).card : ℤ) = 6) ∧
    (∀ t ∈ T, (∑ s ∈ S, A t s) = 3 ∧ ((extNbrs A T t).card : ℤ) = 6) := by
  have hsum_S_comm : ∀ x : Fin 25, (∑ s ∈ S, A r s * A s x) = ∑ s ∈ S, A x s := by
    intro x
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [hroot.red_in_S s hs, one_mul, h.symm]
  have hcomm_decomp : ∀ x : Fin 25,
      common A r x = (if x = r then 0 else A r x * A r x * 0) +
        (∑ s ∈ S, A x s) + (∑ t ∈ T, A r t * A t x) := by
    intro x
    unfold common
    rw [sum_partition S T r hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover
      (fun z => A r z * A z x), h.loopless r, zero_mul]
    rw [hsum_S_comm x]
    ring_nf
    simp
  have hT_zero : ∀ x : Fin 25, (∑ t ∈ T, A r t * A t x) = 0 := fun x =>
    Finset.sum_eq_zero (fun t ht => by rw [hroot.blue_in_T t ht, zero_mul])
  constructor
  · intro s hsS
    have hsr_ne : s ≠ r := fun he => hroot.v_not_in_S (he ▸ hsS)
    have hars : A r s = 1 := hroot.red_in_S s hsS
    have hd0 := pair_deficit_zero_of_row_zero h r s hr_row
    have hcom := red_common h r s hars
    rw [hd0, sub_zero] at hcom
    have hdec := hcomm_decomp s
    rw [hT_zero s, add_zero] at hdec
    have hS2 : (∑ u ∈ S, A s u) = 2 := by
      by_cases hsr : s = r
      · exact absurd hsr hsr_ne
      · simp only [hsr, ↓reduceIte] at hdec
        omega
    have hpart := deg_partition h hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover (u := s)
    unfold dH at hpart
    have hsr1 : A s r = 1 := (h.symm s r).trans hars
    have hTsym : (∑ z ∈ T, A z s) = ∑ t ∈ T, A s t :=
      Finset.sum_congr rfl (fun t _ => h.symm t s)
    have hTcard : (∑ t ∈ T, A s t) = ((extNbrs A T s).card : ℤ) := by
      unfold extNbrs
      exact sum_filter_one_eq_card T (A s) (fun t _ => h.binary s t)
    have hds9 := hu_deg s hsr_ne
    exact ⟨hS2, by omega⟩
  · intro t htT
    have htr_ne : t ≠ r := fun he => hroot.v_not_in_T (he ▸ htT)
    have hart : A r t = 0 := hroot.blue_in_T t htT
    have hd0 := pair_deficit_zero_of_row_zero h r t hr_row
    have hcom := blue_pair_red_common (A := A) 2 9 r t (Ne.symm htr_ne) hart
    rw [hr_deg, hu_deg t htr_ne, hd0] at hcom
    norm_num at hcom
    have hdec := hcomm_decomp t
    rw [hT_zero t, add_zero] at hdec
    have hS3 : (∑ s ∈ S, A t s) = 3 := by
      simp only [htr_ne, ↓reduceIte] at hdec
      omega
    have hpart := deg_partition h hroot.v_not_in_S hroot.v_not_in_T hroot.disjoint hroot.cover (u := t)
    unfold dH at hpart
    have htr0 : A t r = 0 := (h.symm t r).trans hart
    have hTsym : (∑ z ∈ T, A z t) = ∑ z ∈ T, A t z :=
      Finset.sum_congr rfl (fun z _ => h.symm z t)
    have hTcard : (∑ z ∈ T, A t z) = ((extNbrs A T t).card : ℤ) := by
      unfold extNbrs
      exact sum_filter_one_eq_card T (A t) (fun z _ => h.binary t z)
    have hdt9 := hu_deg t htr_ne
    exact ⟨hS3, by omega⟩

#print axioms unique_low_setup_112
#print axioms S_and_T_degrees_112
end LeapsInBounds.Proofs.BookRamseyOneLow112
