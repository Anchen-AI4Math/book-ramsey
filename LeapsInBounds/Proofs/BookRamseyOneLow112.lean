module
public import LeapsInBounds.Proofs.BookRamseyLowCheck112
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
theorem exclude_112_of_cover_and_certs
    {surv828 : List (List ℕ)} {masks112 : List (List ℕ)}
    (hStageA : ∀ d : List ℕ, validDeficit28 d = true → isLexMinD8 d = true → d ∈ surv828)
    (hStageB : ∀ d ∈ surv828, ∀ ms : List ℕ, validDecomp112 d ms = true → canonMask16 ms ∈ masks112)
    (hStageC : ∀ M ∈ masks112, ∃ c : Cert112, check112 (cfg112 M) (initState112 M) c = true) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → (∀ u, deg A u ≤ 9) → redEdgeCount A = 112 → False := by
  classical
  intro A h cap h112
  obtain ⟨r, S, T, ψ, root, ht, hu, _, dt, cyc, valid, least⟩ :=
    canonical_deficit_112 h cap h112
  have h3 : ∀ t ∈ T, (∑ s ∈ S, A t s) = 3 := fun t m => (dt t m).1
  obtain ⟨β, decomp⟩ := sorted_decomp_112 h root ht hu h3 cyc
  obtain ⟨ψ', β', cyc', eq⟩ := canonical_attachment_112 cyc β
  let M := (List.finRange 16).map fun z => mask8 A ψ' (β' z).1
  have mem : M ∈ masks112 := by
    unfold M
    rw [eq]
    exact hStageB _ (hStageA _ valid least) _ decomp
  obtain ⟨cert, ok⟩ := hStageC M mem
  have len : M.length = 16 := by simp [M]
  have spec : ∀ z : Fin 16, M.getD z.val 0 = mask8 A ψ' (β' z).1 := by
    intro z
    simp [M, List.getD_eq_getElem?_getD, z.isLt]
  have three : ∀ z : Fin 16, bitCount 8 (M.getD z.val 0) = 3 := by
    intro z
    rw [spec z]
    exact bitCount_mask8 A ψ' _ (h3 _ (β' z).2) (fun s _ => h.binary _ s)
  have R := realized_cfg112 h root hu h3 (fun t m => (dt t m).2) cyc' β' M len spec
  exact check112_sound _ _ cert ok R (initState112_valid h β' M len three R)

#print axioms exclude_112_of_cover_and_certs
end LeapsInBounds.Proofs.BookRamseyOneLow112
