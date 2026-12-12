module

public import LeapsInBounds.Proofs.BookRamseyLowMask112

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
theorem capAt8_symm_dih : ∀ (s : Bool) (rot : Fin 8) (i j : Fin 8), i.val < j.val →
    let a := dih8 s rot.val i.val
    let b := dih8 s rot.val j.val
    capAt8 (if a < b then a else b) (if a < b then b else a) = capAt8 i.val j.val := by
  decide

theorem pairs8_getD_lt :
    ((List.finRange 28).all fun k =>
      let p := pairs8.getD k.val (0, 0)
      decide (p.1 < p.2 ∧ p.2 < 8)) = true := by
  decide

theorem pairs8_getD_pair (k : Fin 28) :
    (pairs8.getD k.val (0, 0)).1 < (pairs8.getD k.val (0, 0)).2 ∧
      (pairs8.getD k.val (0, 0)).2 < 8 := by
  have h := List.all_eq_true.mp pairs8_getD_lt k (List.mem_finRange k)
  simpa using h

theorem pairs8_idxOf_spec :
    ((List.finRange 28).all fun k =>
      let p := pairs8.getD k.val (0, 0)
      pairs8.idxOf p == k.val) = true := by
  decide

theorem pairs8_idxOf_perm_spec :
    (auts8.all fun sr => (List.finRange 28).all fun k =>
      let p := pairs8.getD k.val (0, 0)
      let a := dih8 sr.1 sr.2.val p.1
      let b := dih8 sr.1 sr.2.val p.2
      let q := if a < b then (a, b) else (b, a)
      let idx := (pairPerm8 sr.1 sr.2.val).getD k.val 0
      decide (idx < 28) && (pairs8.getD idx (0, 0) == q)) = true := by
  decide

theorem cap8_getD_eq (k : Fin 28) :
    cap8.getD k.val 0 = capAt8 (pairs8.getD k.val (0, 0)).1 (pairs8.getD k.val (0, 0)).2 := by
  revert k; decide

theorem pairs8_row_sum_eq :
    ((List.finRange 8).all fun i =>
      ((List.finRange 28).map fun k =>
        let p := pairs8.getD k.val (0, 0)
        if p.1 == i.val || p.2 == i.val then cap8.getD k.val 0 else 0).sum == 15) = true := by
  decide


noncomputable def dList (A : Fin 25 → Fin 25 → ℤ) {S : Finset (Fin 25)}
    (T : Finset (Fin 25)) (ψ : Fin 8 ≃ {u // u ∈ S}) : List ℕ :=
  (List.finRange 28).map fun k =>
    let p := pairs8.getD k.val (0, 0)
    let hp := pairs8_getD_pair k
    cap8.getD k.val 0 - pairMult8 A T ψ ⟨p.1, Nat.lt_trans hp.1 hp.2⟩ ⟨p.2, hp.2⟩

theorem dList_len (A : Fin 25 → Fin 25 → ℤ) {S : Finset (Fin 25)}
    (T : Finset (Fin 25)) (ψ : Fin 8 ≃ {u // u ∈ S}) :
    (dList A T ψ).length = 28 := by
  simp [dList]

set_option maxHeartbeats 600000 in
theorem dList_relabel {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)}
    (T : Finset (Fin 25)) (ψ : Fin 8 ≃ {u // u ∈ S}) (s : Bool) (rot : Fin 8) :
    dList A T ((dihEquiv s rot).trans ψ) = permD8 s rot.val (dList A T ψ) := by
  have hsr : (s, rot) ∈ auts8 := by
    simp only [auts8, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨s, by cases s <;> simp, rot, List.mem_finRange rot, rfl⟩
  apply List.ext_getElem
  · simp [dList, permD8, pairPerm8, pairs8_len]
  · intro k hk1 hk2
    have hk28 : k < 28 := by simp [dList] at hk1; exact hk1
    let fk : Fin 28 := ⟨k, hk28⟩
    have hperm := List.all_eq_true.mp (List.all_eq_true.mp pairs8_idxOf_perm_spec (s, rot) hsr)
      fk (List.mem_finRange fk)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hperm
    obtain ⟨hidx_lt, hq_eq⟩ := hperm
    let idxFin : Fin 28 := ⟨(pairPerm8 s rot.val).getD k 0, hidx_lt⟩
    have hgetL : (dList A T ((dihEquiv s rot).trans ψ))[k]'hk1 =
        cap8.getD k 0 - pairMult8 A T ((dihEquiv s rot).trans ψ)
          ⟨(pairs8.getD k (0, 0)).1, Nat.lt_trans (pairs8_getD_pair fk).1 (pairs8_getD_pair fk).2⟩
          ⟨(pairs8.getD k (0, 0)).2, (pairs8_getD_pair fk).2⟩ := by
      simp [dList]
    have hgetR : (permD8 s rot.val (dList A T ψ))[k]'hk2 =
        cap8.getD idxFin.val 0 - pairMult8 A T ψ
          ⟨(pairs8.getD idxFin.val (0, 0)).1, Nat.lt_trans (pairs8_getD_pair idxFin).1 (pairs8_getD_pair idxFin).2⟩
          ⟨(pairs8.getD idxFin.val (0, 0)).2, (pairs8_getD_pair idxFin).2⟩ := by
      have hkp : k < (pairPerm8 s rot.val).length := by simpa [permD8] using hk2
      have get : ∀ i : Fin 28, (dList A T ψ).getD i.val 0 =
          cap8.getD i.val 0 - pairMult8 A T ψ
            ⟨(pairs8.getD i.val (0,0)).1, Nat.lt_trans (pairs8_getD_pair i).1 (pairs8_getD_pair i).2⟩
            ⟨(pairs8.getD i.val (0,0)).2, (pairs8_getD_pair i).2⟩ := by
        intro i
        simp [dList, List.getD_eq_getElem?_getD, i.isLt]
      unfold permD8 at hk2 ⊢
      simp only [List.getElem_map]
      have e : (pairPerm8 s rot.val)[k]'hkp = idxFin.val := by
        simp [idxFin, List.getD_eq_getElem?_getD, hkp]
      rw [e]
      exact get idxFin
    rw [hgetL, hgetR]
    have hcap_eq : cap8.getD idxFin.val 0 = cap8.getD k 0 := by
      have hc : ∀ (s : Bool) (r : Fin 8) (j : Fin 28),
          cap8.getD ((pairPerm8 s r.val).getD j.val 0) 0 = cap8.getD j.val 0 := by decide
      exact hc s rot fk
    rw [hcap_eq]
    congr 1
    have hmult_eq : pairMult8 A T ((dihEquiv s rot).trans ψ)
        ⟨(pairs8.getD k (0, 0)).1, Nat.lt_trans (pairs8_getD_pair fk).1 (pairs8_getD_pair fk).2⟩
        ⟨(pairs8.getD k (0, 0)).2, (pairs8_getD_pair fk).2⟩ =
        pairMult8 A T ψ
          ⟨(pairs8.getD idxFin.val (0, 0)).1, Nat.lt_trans (pairs8_getD_pair idxFin).1 (pairs8_getD_pair idxFin).2⟩
          ⟨(pairs8.getD idxFin.val (0, 0)).2, (pairs8_getD_pair idxFin).2⟩ := by
      have hp := hq_eq
      change pairs8.getD idxFin.val (0, 0) = _ at hp
      have ha_lt := dih8_lt s rot.val (pairs8.getD k (0, 0)).1
      have hb_lt := dih8_lt s rot.val (pairs8.getD k (0, 0)).2
      split_ifs at hp with hlt
      · have h1 : (pairs8.getD idxFin.val (0, 0)).1 = dih8 s rot.val (pairs8.getD k (0, 0)).1 :=
          congrArg Prod.fst hp
        have h2 : (pairs8.getD idxFin.val (0, 0)).2 = dih8 s rot.val (pairs8.getD k (0, 0)).2 :=
          congrArg Prod.snd hp
        change pairMult8 A T ψ ((dihEquiv s rot) _) ((dihEquiv s rot) _) = _
        congr 1 <;> apply Fin.ext
        all_goals first | exact h1.symm | exact h2.symm
      · have h1 : (pairs8.getD idxFin.val (0, 0)).1 = dih8 s rot.val (pairs8.getD k (0, 0)).2 :=
          congrArg Prod.fst hp
        have h2 : (pairs8.getD idxFin.val (0, 0)).2 = dih8 s rot.val (pairs8.getD k (0, 0)).1 :=
          congrArg Prod.snd hp
        rw [pairMult8_symm A T ψ]
        change pairMult8 A T ψ ((dihEquiv s rot) _) ((dihEquiv s rot) _) = _
        congr 1 <;> apply Fin.ext
        all_goals first | exact h1.symm | exact h2.symm
    exact hmult_eq

/-- 4-subset quadratic filter on the pair-deficit list `D` (`|w| = 4`):
`∑_{p ⊆ w} D_p ≤ (∑_{p ⊆ w} cap8_p) - 8`. -/
def quad4SubOK (d : List ℕ) (wMask : ℕ) : Bool :=
  let dSum := ((List.finRange 28).map fun k =>
    let p := pairs8.getD k.val (0, 0)
    if wMask.testBit p.1 && wMask.testBit p.2 then d.getD k.val 0 else 0).sum
  let cSum := ((List.finRange 28).map fun k =>
    let p := pairs8.getD k.val (0, 0)
    if wMask.testBit p.1 && wMask.testBit p.2 then cap8.getD k.val 0 else 0).sum
  decide (dSum + 8 ≤ cSum)

def w4Masks : List ℕ :=
  (List.range 256).filter fun m => bitCount 8 m == 4

def validDeficit28 (d : List ℕ) : Bool :=
  (d.length == 28) &&
  ((List.finRange 28).all fun k => decide (d.getD k.val 0 ≤ cap8.getD k.val 0)) &&
  ((List.finRange 8).all fun i =>
    ((List.finRange 28).map fun k =>
      let p := pairs8.getD k.val (0, 0)
      if p.1 == i.val || p.2 == i.val then d.getD k.val 0 else 0).sum == 3) &&
  w4Masks.all (quad4SubOK d)

#print axioms dList_relabel
end LeapsInBounds.Proofs.BookRamseyOneLow112
