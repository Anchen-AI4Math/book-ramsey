module
public import LeapsInBounds.Proofs.OneLow112.WeightedPilot
public import LeapsInBounds.Proofs.OneLow112.StageA
public import Mathlib.Data.List.FinRange
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Packed

open LeapsInBounds.Proofs.BookRamseyOneLow112
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.WeightedEdgeCover
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycles

def Certified (d : List ℕ) : Prop :=
  ∀ ms, validDecomp112 d ms = true →
    ∃ (s : Bool) (rot : Fin 8) (c : Cert112),
      let a := permMasks16 s rot.val ms
      check112 (cfg112 a) (initState112 a) c = true

/-- Sort the outside vertices after the dihedral action supplied by the leaf. -/
theorem reject {A : Fin 25 → Fin 25 → ℤ} {r : Fin 25} {S T : Finset (Fin 25)}
    {ψ : Fin 8 ≃ {u // u ∈ S}} (h : Avoiding 2 9 A) (root : RootPartition A r S T)
    (ht : T.card = 16) (hu : ∀ u, u ≠ r → deg A u = 9)
    (dt : ∀ t ∈ T, (∑ s ∈ S, A t s) = 3 ∧ ((extNbrs A T t).card : ℤ) = 6)
    (cyc : C8Labeling A S ψ) (hc : Certified (dList A T ψ)) : False := by
  classical
  have h3 : ∀ t ∈ T, (∑ s ∈ S, A t s) = 3 := fun t m => (dt t m).1
  obtain ⟨β, decomp⟩ := sorted_decomp_112 h root ht hu h3 cyc
  obtain ⟨s,rot,c,ok⟩ := hc _ decomp
  let ψ' := (dihEquiv s rot).symm.trans ψ
  have cyc' : C8Labeling A S ψ' := relabelInv_isC8 cyc s rot
  let f := fun z : Fin 16 => mask8 A ψ' (β z).1
  let σ := Tuple.sort f
  let β' := σ.trans β
  let M := (List.finRange 16).map fun z => mask8 A ψ' (β' z).1
  have e : M = permMasks16 s rot.val ((List.finRange 16).map fun z => mask8 A ψ (β z).1) := by
    have p : M.Perm ((List.finRange 16).map f) := by
      simpa [M,β',f,Function.comp_def] using σ.map_finRange_perm.map f
    have q : ((List.finRange 16).map f) =
        ((List.finRange 16).map fun z => mask8 A ψ (β z).1).map (permMask8 s rot.val) := by
      rw [List.map_map]
      congr 1
      funext z
      exact mask8_relabelInv ψ s rot (β z).1
    have orderedM : M.Pairwise (· ≤ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [M,List.getElem_map,List.getElem_finRange]
      exact Tuple.monotone_sort f (by simp [Fin.le_def]; exact hij.le)
    rw [q] at p
    unfold permMasks16
    exact (p.trans (List.mergeSort_perm _ _).symm).eq_of_pairwise
      (fun x y _ _ a b => le_antisymm a b) orderedM (List.pairwise_mergeSort' _ _)
  have len : M.length = 16 := by simp [M]
  have spec : ∀ z : Fin 16, M.getD z.val 0 = mask8 A ψ' (β' z).1 := by
    intro z
    simp [M, List.getD_eq_getElem?_getD, z.isLt]
  have three : ∀ z : Fin 16, bitCount 8 (M.getD z.val 0) = 3 := by
    intro z
    rw [spec z]
    exact bitCount_mask8 A ψ' _ (h3 _ (β' z).2) (fun u _ => h.binary _ u)
  have R := realized_cfg112 h root hu h3 (fun t m => (dt t m).2) cyc' β' M len spec
  have checked : check112 (cfg112 M) (initState112 M) c = true := by rw [e]; exact ok
  exact check112_sound _ _ c checked R (initState112_valid h β' M len three R)

/-- One canonical deficit eliminated from the graph branch, without any table hypotheses. -/
theorem remaining_112 {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (cap : ∀ u, deg A u ≤ 9) (h112 : redEdgeCount A = 112) :
    ∃ d ∈ surv828, d ≠ survSep00 ∧ ¬Certified d := by
  obtain ⟨r,S,T,ψ,root,ht,hu,_,dt,cyc,valid,least⟩ := canonical_deficit_112 h cap h112
  have bad := reject h root ht hu dt cyc
  refine ⟨_,Prefix.stageA_ok _ valid least,?_,bad⟩
  intro e
  rw [e] at bad
  exact bad Pilot.sep_certified

#print axioms remaining_112
end LeapsInBounds.Proofs.OneLow112.Packed
