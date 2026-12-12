module

public import LeapsInBounds.Proofs.BookRamseyLowBridge112

@[expose] public section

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
open LeapsInBounds.Proofs.WeightedEdgeCover
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycles
theorem lexLeNatList_refl (a : List ℕ) : lexLeNatList a a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [lexLeNatList, ih]

theorem lexLeNatList_total (a b : List ℕ) :
    lexLeNatList a b = true ∨ lexLeNatList b a = true := by
  induction a generalizing b with
  | nil => left; simp [lexLeNatList]
  | cons x xs ih =>
      cases b with
      | nil => right; simp [lexLeNatList]
      | cons y ys =>
          unfold lexLeNatList
          by_cases h1 : x < y
          · left; simp [h1]
          · by_cases h2 : y < x
            · right; simp [h2]
            · simp only [h1, h2, ↓reduceIte]
              exact ih ys

theorem lexLeNatList_trans {a b c : List ℕ}
    (hab : lexLeNatList a b = true) (hbc : lexLeNatList b c = true) :
    lexLeNatList a c = true := by
  induction a generalizing b c with
  | nil => simp [lexLeNatList]
  | cons x xs ih =>
      cases b with
      | nil => simp [lexLeNatList] at hab
      | cons y ys =>
          cases c with
          | nil => simp [lexLeNatList] at hbc
          | cons z zs =>
              unfold lexLeNatList at hab hbc ⊢
              by_cases hxy : x < y
              · simp only [hxy, ↓reduceIte] at hab
                by_cases hyz : y < z
                · have : x < z := lt_trans hxy hyz; simp [this]
                · by_cases hzy : z < y
                  · simp [hyz, hzy] at hbc
                  · have : x < z := by omega
                    simp [this]
              · by_cases hyx : y < x
                · simp [hxy, hyx] at hab
                · simp only [hxy, hyx, ↓reduceIte] at hab
                  have hxeq : x = y := by omega
                  subst hxeq
                  split_ifs at hbc ⊢ <;> first | rfl | contradiction | exact ih hab hbc

theorem lexLeNatList_antisymm {a b : List ℕ}
    (hab : lexLeNatList a b = true) (hba : lexLeNatList b a = true)
    (hlen : a.length = b.length) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          unfold lexLeNatList at hab hba
          by_cases hxy : x < y
          · simp [hxy, Nat.not_lt_of_ge hxy.le] at hba
          · by_cases hyx : y < x
            · simp [hxy, hyx] at hab
            · have hxy_eq : x = y := by omega
              subst hxy_eq
              simp only [lt_irrefl, ↓reduceIte] at hab hba
              congr 1
              exact ih hab hba (by simpa using hlen)

theorem exists_minLexOver {α : Type*} (l : List α) (hl : l ≠ []) (f : α → List ℕ) :
    ∃ x ∈ l, ∀ y ∈ l, lexLeNatList (f x) (f y) = true := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
      cases t with
      | nil => exact ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact lexLeNatList_refl _⟩
      | cons b bs =>
          obtain ⟨m, hm_mem, hm_le⟩ := ih (by simp)
          by_cases ham : lexLeNatList (f a) (f m) = true
          · refine ⟨a, by simp, fun y hy => ?_⟩
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy'
            · exact lexLeNatList_refl _
            · exact lexLeNatList_trans ham (hm_le y (List.mem_cons.mpr hy'))
          · have hma : lexLeNatList (f m) (f a) = true := by
              rcases lexLeNatList_total (f a) (f m) with h1 | h2
              · exact absurd h1 ham
              · exact h2
            refine ⟨m, by simp [hm_mem], fun y hy => ?_⟩
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy'
            · exact hma
            · exact hm_le y (List.mem_cons.mpr hy')

theorem dih8_comp_mem :
    ∀ (s1 : Bool) (r1 : Fin 8) (s2 : Bool) (r2 : Fin 8),
      (auts8.any fun c => (List.finRange 8).all fun i =>
        dih8 s1 r1.val (dih8 s2 r2.val i.val) == dih8 c.1 c.2.val i.val) = true := by
  decide

theorem canonical_deficit_112 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (cap : ∀ u, deg A u ≤ 9) (h112 : redEdgeCount A = 112) :
    ∃ (r : Fin 25) (S T : Finset (Fin 25)) (ψ : Fin 8 ≃ {u // u ∈ S}),
      RootPartition A r S T ∧ T.card = 16 ∧ (∀ u, u ≠ r → deg A u = 9) ∧
      (∀ s ∈ S, ((extNbrs A T s).card : ℤ) = 6) ∧
      (∀ t ∈ T, (∑ s ∈ S, A t s) = 3 ∧ ((extNbrs A T t).card : ℤ) = 6) ∧
      C8Labeling A S ψ ∧ validDeficit28 (dList A T ψ) = true ∧
      isLexMinD8 (dList A T ψ) = true := by
  obtain ⟨r, hroot, hScard, hTcard, hr_deg, hu_deg, hr_row⟩ := unique_low_setup_112 h cap h112
  obtain ⟨hS_all, hT_all⟩ := S_and_T_degrees_112 h hroot hr_deg hu_deg hr_row
  have hS_Tdeg : ∀ s ∈ redNeighbors A r, ((extNbrs A (Finset.univ \ insert r (redNeighbors A r)) s).card : ℤ) = 6 :=
    fun s hs => (hS_all s hs).2
  have hT_Sdeg : ∀ t ∈ (Finset.univ \ insert r (redNeighbors A r)), (∑ s ∈ redNeighbors A r, A t s) = 3 :=
    fun t ht => (hT_all t ht).1
  obtain ⟨r2, φ, hr2, _, hL⟩ := low_cycle_112 h cap h112
  have e : r2 = r := by by_contra ne; have := hu_deg r2 ne; omega
  subst r2
  have hC0 := c8Labeling_of_canon hL
  let S := redNeighbors A r
  let T := Finset.univ \ insert r S
  let fD : Bool × Fin 8 → List ℕ := fun sr =>
    dList A T ((dihEquiv sr.1 sr.2).trans (equivOfLabeling8 hL))
  obtain ⟨sr1, _, hsr1_min⟩ := exists_minLexOver auts8 (by decide) fD
  let ψ₁ := (dihEquiv sr1.1 sr1.2).trans (equivOfLabeling8 hL)
  have hC₁ : C8Labeling A S ψ₁ := relabel_isC8 hC0 sr1.1 sr1.2
  have hd_val : validDeficit28 (dList A T ψ₁) = true :=
    dList_validDeficit28 h hroot hTcard hu_deg hS_Tdeg hT_Sdeg hC₁
  have hd_lex : isLexMinD8 (dList A T ψ₁) = true := by
    unfold isLexMinD8
    rw [List.all_eq_true]
    intro sr hsr
    rw [← dList_relabel T ψ₁ sr.1 sr.2]
    obtain ⟨c, hc_mem, hc_eq⟩ := List.any_eq_true.mp (dih8_comp_mem sr1.1 sr1.2 sr.1 sr.2)
    have heqψ : (dihEquiv sr.1 sr.2).trans ψ₁ = (dihEquiv c.1 c.2).trans (equivOfLabeling8 hL) := by
      apply Equiv.ext; intro i; apply congrArg (equivOfLabeling8 hL); apply Fin.ext; exact beq_iff_eq.mp (List.all_eq_true.mp hc_eq i (List.mem_finRange i))
    rw [heqψ]
    exact hsr1_min c hc_mem
  exact ⟨r, S, T, ψ₁, hroot, hTcard, hu_deg, hS_Tdeg, hT_all, hC₁, hd_val, hd_lex⟩
#print axioms canonical_deficit_112
end LeapsInBounds.Proofs.BookRamseyOneLow112
