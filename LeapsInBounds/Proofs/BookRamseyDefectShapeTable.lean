module
public import LeapsInBounds.Proofs.BookRamseyDefectPositions
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


open Positions

abbrev Kind := Fin 4
abbrev Code := Fin 21
abbrev Cell := Fin 15

def rep : Kind → Cell → Mask :=
  ![![11,21,21,42,50,44,9,9,33,6,18,18,36,36,24],
    ![11,21,37,26,50,44,9,9,17,6,18,34,20,36,40],
    ![11,21,25,38,42,52,5,9,33,18,18,18,12,36,40],
    ![11,37,25,22,50,44,5,9,17,10,18,34,20,36,40]]

def shape : Code → Kind := ![0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,3,3]

def turn : Code → I → I :=
  ![![0,1,2,3,4,5],
    ![1,2,3,4,5,0],
    ![0,5,4,3,2,1],
    ![1,0,5,4,3,2],
    ![0,1,2,3,4,5],
    ![1,2,3,4,5,0],
    ![2,3,4,5,0,1],
    ![3,4,5,0,1,2],
    ![4,5,0,1,2,3],
    ![5,0,1,2,3,4],
    ![0,5,4,3,2,1],
    ![1,0,5,4,3,2],
    ![2,1,0,5,4,3],
    ![3,2,1,0,5,4],
    ![4,3,2,1,0,5],
    ![5,4,3,2,1,0],
    ![0,1,2,3,4,5],
    ![1,2,3,4,5,0],
    ![2,3,4,5,0,1],
    ![0,1,2,3,4,5],
    ![0,5,4,3,2,1]]

def assigned : Code → Cell → Mask :=
  ![![11,21,21,42,50,44,9,9,33,6,18,18,36,36,24],
    ![22,42,42,21,37,25,18,18,3,12,36,36,9,9,48],
    ![41,21,21,42,38,26,9,9,3,48,36,36,18,18,12],
    ![19,42,42,21,13,52,18,18,6,33,9,9,36,36,24],
    ![11,21,37,26,50,44,9,9,17,6,18,34,20,36,40],
    ![22,42,11,52,37,25,18,18,34,12,36,5,40,9,17],
    ![44,21,22,41,11,50,36,36,5,24,9,10,17,18,34],
    ![25,42,44,19,22,37,9,9,10,48,18,20,34,36,5],
    ![50,21,25,38,44,11,18,18,20,33,36,40,5,9,10],
    ![37,42,50,13,25,22,36,36,40,3,9,17,10,18,20],
    ![41,21,19,44,38,26,9,9,5,48,36,34,20,18,10],
    ![19,42,38,25,13,52,18,18,10,33,9,5,40,36,20],
    ![38,21,13,50,26,41,36,36,20,3,18,10,17,9,40],
    ![13,42,26,37,52,19,9,9,40,6,36,20,34,18,17],
    ![26,21,52,11,41,38,18,18,17,12,9,40,5,36,34],
    ![52,42,41,22,19,13,36,36,34,24,18,17,10,9,5],
    ![11,21,25,38,42,52,5,9,33,18,18,18,12,36,40],
    ![22,42,50,13,21,41,10,18,3,36,36,36,24,9,17],
    ![44,21,37,26,42,19,20,36,6,9,9,9,48,18,34],
    ![11,37,25,22,50,44,5,9,17,10,18,34,20,36,40],
    ![41,19,13,52,38,26,17,9,5,40,36,34,20,18,10]]

def expected (c : Code) (j : J) : ℤ :=
  (Finset.univ.filter fun z => pattern j = assigned c z).card

def accepts (n : Profile) : Prop :=
  0 ≤ n 12 ∧ 0 ≤ n 13 ∧ (∀ i : I, lineCt n i = 3) ∧
    ∀ i : I, pairCt n i (i+2) ≤ 2

instance (n : Profile) : Decidable (accepts n) := by unfold accepts; infer_instance

def covered (w : Word) : Prop :=
  accepts (decode w) → ∃ c : Code, ∀ j : J, decode w j = expected c j

instance (w : Word) : Decidable (covered w) := by unfold covered; infer_instance

set_option maxHeartbeats 5000000 in
theorem words : ∀ a b c d e f : Fin 3, covered ![a,b,c,d,e,f] := by
  decide +kernel

theorem classified {n : Profile} (h : Counts n) : ∃ c : Code, n = expected c := by
  obtain ⟨w,rfl⟩ := reconstruct h
  have ha : accepts (decode w) := by
    refine ⟨h.nn 12,h.nn 13,h.line,fun i => ?_⟩
    have he : ∀ i : I, i ≠ i+2 ∧ target i (i+2) = 2 := by decide +kernel
    exact le_trans (h.pair _ _ (he i).1) (he i).2.le
  have H : covered w := by
    have hw : w = ![w 0,w 1,w 2,w 3,w 4,w 5] := by
      funext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide +kernel
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    rw [hw]
    exact words _ _ _ _ _ _
  obtain ⟨c,hc⟩ := H ha
  exact ⟨c,funext hc⟩

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor
