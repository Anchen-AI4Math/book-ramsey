module
public import LeapsInBounds.Proofs.BookRamseyDefectPathFinish
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04
public import LeapsInBounds.Proofs.BookRamseyDefectPathFull04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 50000000
set_option maxRecDepth 16384

local instance : NeZero p.n := ⟨by decide⟩

private def witnesses : List (List Finish) :=
  [[],
   [],
   [],
   [],
   [.cut [17,21],
    .cut [9,10,17],
    .cut [9,15,17,8],
    .cut [10,15,17]],
   [],
   [.cut [10,15,7],
    .combo ⟨[(10,false),(13,false),(14,false),(15,false),(15,false),(21,false)],[(9,false),(11,false),(12,false)],[[9,10,15,17],[9,10,15,17],[11,12,15,17],[11,12,15,17],[10,13,14,15,21,7],[10,13,14,15,21,7]]⟩ [],
    .cut [15,17],
    .cut [15,17]],
   [],
   [],
   [.cut [9,11,15,8],
    .cut [9,11,16],
    .cut [11,21],
    .cut [11,15,16]],
   [.cut [9,11],
    .cut [9,11],
    .cut [9,16,7],
    .combo ⟨[(9,true),(9,true),(16,true),(19,true),(20,true),(21,true)],[(15,true),(17,true),(18,true)],[[9,11,15,16],[9,11,15,16],[9,11,17,18],[9,11,17,18],[9,16,19,20,21,7],[9,16,19,20,21,7]]⟩ []],
   [],
   [.cut [9,10,15],
    .cut [14,15,7],
    .cut [9,12,15],
    .cut [9,20,7]],
   [],
   [.cut [12,15,17],
    .cut [9,12,16],
    .full 0 false,
    .cut [12,15,17]],
   [.cut [9,11],
    .cut [9,11],
    .cut [13,8],
    .cut [13,8]],
   [],
   [],
   [.cut [9,15,18],
    .cut [14,15,7],
    .cut [9,15,16],
    .cut [9,20,7]],
   [],
   [.full 1 false,
    .cut [9,11,18],
    .cut [9,11,18],
    .cut [10,14,15]],
   [.cut [19,8],
    .cut [19,8],
    .cut [15,17],
    .cut [15,17]]]

private def replay (i : ℕ) : Bool :=
  checkFinish twelve[4] survivor4Full
    (fun j => (survivor4Rows.getD i []).getD j.val 0) (witnesses.getD i [])

private theorem ok0 : replay 0 = true := by decide +kernel
private theorem ok1 : replay 1 = true := by decide +kernel
private theorem ok2 : replay 2 = true := by decide +kernel
private theorem ok3 : replay 3 = true := by decide +kernel
private theorem ok4 : replay 4 = true := by decide +kernel
private theorem ok5 : replay 5 = true := by decide +kernel
private theorem ok6 : replay 6 = true := by decide +kernel
private theorem ok7 : replay 7 = true := by decide +kernel
private theorem ok8 : replay 8 = true := by decide +kernel
private theorem ok9 : replay 9 = true := by decide +kernel
private theorem ok10 : replay 10 = true := by decide +kernel
private theorem ok11 : replay 11 = true := by decide +kernel
private theorem ok12 : replay 12 = true := by decide +kernel
private theorem ok13 : replay 13 = true := by decide +kernel
private theorem ok14 : replay 14 = true := by decide +kernel
private theorem ok15 : replay 15 = true := by decide +kernel
private theorem ok16 : replay 16 = true := by decide +kernel
private theorem ok17 : replay 17 = true := by decide +kernel
private theorem ok18 : replay 18 = true := by decide +kernel
private theorem ok19 : replay 19 = true := by decide +kernel
private theorem ok20 : replay 20 = true := by decide +kernel
private theorem ok21 : replay 21 = true := by decide +kernel

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem complete4 (hlp : ClosedFull a twelve[4] survivor4Full)
    (hr : Reduced a b twelve[4]) {z : List ℕ} (hz : z ∈ survivor4Rows)
    (hf : ∀ i, Represents b i (z.getD i.val 0)) : False := by
  obtain ⟨i,hi,hz⟩ := List.mem_iff_getElem.mp hz
  subst z
  have hs : replay i = true := by
    change i < 22 at hi
    interval_cases i
    · exact ok0
    · exact ok1
    · exact ok2
    · exact ok3
    · exact ok4
    · exact ok5
    · exact ok6
    · exact ok7
    · exact ok8
    · exact ok9
    · exact ok10
    · exact ok11
    · exact ok12
    · exact ok13
    · exact ok14
    · exact ok15
    · exact ok16
    · exact ok17
    · exact ok18
    · exact ok19
    · exact ok20
    · exact ok21
  unfold replay at hs
  rw [show survivor4Rows.getD i [] = survivor4Rows[i] by simp [List.getD,hi]] at hs
  exact checkFinish_sound hlp hr (by decide +kernel) hf hs

#print axioms complete4
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
