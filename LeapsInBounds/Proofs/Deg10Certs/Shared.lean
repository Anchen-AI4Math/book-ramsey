module

public import LeapsInBounds.Proofs.BookRamseyDegreeTenCycles

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10Certs

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycles
open LeapsInBounds.Proofs.WeightedEdgeCover

def longK (g : ℕ) : List ℕ :=
  match g with
  | 14 => [66, 5, 10, 20, 40, 80, 33, 0, 0, 0]
  | 15 => [66, 5, 10, 20, 40, 80, 33, 256, 128, 0]
  | 16 => [130, 5, 10, 20, 40, 80, 160, 65, 0, 0]
  | 17 => [130, 5, 10, 20, 40, 80, 160, 65, 512, 256]
  | 18 => [258, 5, 10, 20, 40, 80, 160, 320, 129, 0]
  | _ => []

def checkLongCase (g : ℕ) (M : List ℕ) (cert : CertTree) : Bool :=
  checkCert (cfg10 (longK g) M) 10 (initState10 M) cert

theorem exclude_of_zip_all {entries : List (ℕ × List ℕ)} {certs : List CertTree}
    (hok : (entries.length == certs.length) &&
      (entries.zip certs).all (fun p => checkLongCase p.1.1 p.1.2 p.2) = true)
    {g : ℕ} {M : List ℕ} (hmem : (g, M) ∈ entries) :
    ∃ cert : CertTree, checkLongCase g M cert = true := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  have hkc : k < certs.length := by omega
  refine ⟨certs[k], ?_⟩
  have hzip := hok.2 ((entries.zip certs)[k]'(by simp [hk, hkc])) (List.getElem_mem _)
  rw [List.getElem_zip, hget] at hzip
  exact hzip

theorem exclude_long_entry {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    (h : Avoiding 2 9 A) (hmax : ∀ u, deg A u ≤ 10) (hroot : RootedSetup A r S T)
    (hS : S.card = 10) (hT : T.card = 14)
    (α : Fin 10 ≃ {u // u ∈ S}) (β : Fin 14 ≃ {z // z ∈ T})
    (g : ℕ) (M : List ℕ) (cert : CertTree)
    (hMlen : M.length = 14)
    (hK : ∀ a b : Fin 10, ((longK g).getD a.val 0).testBit b.val = decide (A (α a).1 (α b).1 = 1))
    (hM : ∀ (z : Fin 14) (a : Fin 10), (M.getD z.val 0).testBit a.val = decide (A (α a).1 (β z).1 = 1))
    (hchk : checkLongCase g M cert = true)
    (hKlen : (longK g).length = 10 := by decide) : False :=
  exclude_of_deg10_cert h hmax hroot hS hT α β (longK g) M hKlen hMlen hK hM cert hchk

end LeapsInBounds.Proofs.Deg10Certs
