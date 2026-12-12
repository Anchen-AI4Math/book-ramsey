module
public import LeapsInBounds.Proofs.BookRamseyDefectPathSlack

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

local instance : NeZero p.n := ⟨by decide⟩

abbrev Augmented := Dual × List V

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}
  {t : Choice} {f : J → ℕ}

/-- Preserve the known pivot adjacency and require a binary edge within B. -/
def tightColumns (t : Choice) (m : J → ℤ) : List (J → ℤ) :=
  if 0 ≤ innerB m ∧ innerB m ≤ 1 then
    (columns m).filter fun g => g 12 == val t.1 7
  else []

theorem tight_cover (hr : Reduced a b t) (ht : t ∈ twelve)
    (hf : ∀ i, Represents b i (f i)) : firstB b ∈ tightColumns t (countB t f) := by
  obtain ⟨he,hg⟩ := columns_cover hr ht hf
  have hb : row b 7 8 = 0 ∨ row b 7 8 = 1 := hr.1.hA.binary _ _
  rw [tightColumns,← he,if_pos (by omega)]
  exact List.mem_filter.mpr ⟨hg,beq_iff_eq.mpr (congrFun hr.2.1 7)⟩

def checkTight (t : Choice) (f : J → ℕ) (cuts : List Augmented) : Bool :=
  let m := countB t f
  let gs := tightColumns t m
  (gs.length == cuts.length) && (gs.zip cuts).all fun z =>
    validAugmented t (extend t f z.1 (innerB m)) z.2.1 z.2.2

theorem checkTight_sound (hr : Reduced a b t) (ht : t ∈ twelve)
    (hf : ∀ i, Represents b i (f i)) {cuts : List Augmented}
    (ok : checkTight t f cuts = true) : False := by
  have he := (columns_cover hr ht hf).1
  have hg := tight_cover hr ht hf
  simp only [checkTight,Bool.and_eq_true,beq_iff_eq] at ok
  let gs := tightColumns t (countB t f)
  obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp hg
  have hc : i < cuts.length := ok.1 ▸ hi
  have pair : (firstB b,cuts[i]) ∈ gs.zip cuts := by
    have hl : i < (gs.zip cuts).length := by simp [gs,hi,hc]
    have hp := List.getElem_mem (l := gs.zip cuts) hl
    simpa only [List.getElem_zip,gs,hi'] using hp
  have H := List.all_eq_true.mp ok.2 _ pair
  have R := extend_eq hr hf
  rw [he] at R
  exact validAugmented_sound hr R _ _ H

#print axioms checkTight_sound
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
