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
   [.cut [14,20,7],
    .cut [10,16,7],
    .cut [10,13,7],
    .cut [10,7]],
   [.cut [14,20,7],
    .cut [10,16,7],
    .cut [10,13,7],
    .cut [10,7]],
   [.cut [9,12,15],
    .cut [10,13,16,21,7],
    .cut [9,15,18],
    .cut [10,16,19,21,7]],
   [],
   [.cut [9,12,15],
    .cut [18,20],
    .cut [9,15,18],
    .cut [12,14]],
   [.cut [17,21],
    .cut [9,11,8],
    .cut [11,21],
    .cut [14,15,8]],
   [],
   [.cut [16,7,8]],
   [.cut [14,20,7],
    .cut [15,19,7],
    .cut [10,13,7],
    .cut [10,7]],
   [.cut [9,11,12,15],
    .cut [12,18,8],
    .cut [10,14,16],
    .cut [12,18,8]],
   [.cut [9,10],
    .cut [9,10],
    .full 0 false,
    .combo ⟨[(13,false),(14,false),(14,false),(21,false),(21,false)],[(9,false),(9,false)],[[9,15,19],[9,15,19],[9,15,19],[9,20,7],[9,20,7],[9,20,7],[9,11,12,21],[9,11,12,21],[11,12,14,20],[9,12,15,19,20],[11,12,13,14,19],[9,10,13,14,21,8],[9,10,13,14,21,8],[9,10,13,14,21,8],[9,10,14,21,7,8]]⟩ [9,9,9,9,14]],
   [.cut [9,11,19],
    .cut [9,19,7],
    .cut [10,7],
    .cut [10,13,7]],
   [.cut [11,18,8],
    .cut [9,16,20],
    .cut [10,7],
    .cut [9,16,20]],
   [.cut [18,21],
    .cut [9,11,19],
    .cut [11,21],
    .cut [16,8]],
   [.cut [9,10],
    .cut [9,10],
    .cut [9,16,8],
    .cut [14,16,8]],
   [],
   [.cut [11,12],
    .cut [11,12],
    .full 1 false,
    .cut [12,17]],
   [.cut [10,7,8]],
   [.cut [14,20,7],
    .cut [16,19,7],
    .cut [9,13,7],
    .cut [16,7]],
   [.full 3 false,
    .combo ⟨[(19,true),(20,true),(20,true),(21,true),(21,true)],[(15,true),(15,true)],[[9,13,15],[9,13,15],[9,13,15],[14,15,7],[14,15,7],[14,15,7],[14,17,18,20],[15,17,18,21],[15,17,18,21],[9,13,14,15,18],[13,17,18,19,20],[15,16,19,20,21,8],[15,16,19,20,21,8],[15,16,19,20,21,8],[15,16,20,21,7,8]]⟩ [15,15,15,15,20],
    .cut [15,16],
    .cut [15,16]],
   [.cut [9,10,16],
    .cut [12,18,8],
    .cut [9,15,17,18],
    .cut [12,18,8]],
   [.cut [13,15,17],
    .cut [16,7],
    .cut [13,15,7],
    .cut [9,13,7]],
   [.cut [12,17,8],
    .cut [16,7],
    .cut [10,14,15],
    .cut [10,14,15]],
   [.cut [17,21],
    .cut [10,8],
    .cut [12,21],
    .cut [13,15,17]],
   [.cut [10,12,8],
    .cut [10,12,8],
    .cut [15,16],
    .cut [15,16]],
   [],
   [.full 2 false,
    .cut [11,18],
    .cut [17,18],
    .cut [11,18]],
   [.cut [11,13,16]],
   [.cut [10,17,19]],
   [.cut [10,17,19],
    .cut [13,16,20],
    .cut [10,14,19],
    .cut [16,18,20]],
   [.cut [9,15,7],
    .cut [10,16,20],
    .cut [10,14,16],
    .cut [10,14,16]],
   [.cut [9,10,15],
    .cut [9,10,16],
    .cut [9,14,16],
    .cut [10,14,16]],
   [.full 4 false,
    .cut [13,16,20],
    .cut [10,14,19],
    .cut [9,13,7]],
   [.cut [11,13,16],
    .cut [11,13,16],
    .cut [10,12,14],
    .cut [10,12,14]],
   [.cut [9,10,15],
    .cut [9,16,20],
    .cut [9,15,16],
    .cut [10,14,15]],
   [.cut [9,10,15],
    .cut [10,12,20],
    .cut [9,11,13],
    .cut [10,15,16]]]

private def replay (i : ℕ) : Bool :=
  checkFinish twelve[2] survivor2Full
    (fun j => (survivor2Rows.getD i []).getD j.val 0) (witnesses.getD i [])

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
private theorem ok22 : replay 22 = true := by decide +kernel
private theorem ok23 : replay 23 = true := by decide +kernel
private theorem ok24 : replay 24 = true := by decide +kernel
private theorem ok25 : replay 25 = true := by decide +kernel
private theorem ok26 : replay 26 = true := by decide +kernel
private theorem ok27 : replay 27 = true := by decide +kernel
private theorem ok28 : replay 28 = true := by decide +kernel
private theorem ok29 : replay 29 = true := by decide +kernel
private theorem ok30 : replay 30 = true := by decide +kernel
private theorem ok31 : replay 31 = true := by decide +kernel
private theorem ok32 : replay 32 = true := by decide +kernel
private theorem ok33 : replay 33 = true := by decide +kernel
private theorem ok34 : replay 34 = true := by decide +kernel
private theorem ok35 : replay 35 = true := by decide +kernel
private theorem ok36 : replay 36 = true := by decide +kernel

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem complete2 (hlp : ClosedFull a twelve[2] survivor2Full)
    (hr : Reduced a b twelve[2]) {z : List ℕ} (hz : z ∈ survivor2Rows)
    (hf : ∀ i, Represents b i (z.getD i.val 0)) : False := by
  obtain ⟨i,hi,hz⟩ := List.mem_iff_getElem.mp hz
  subst z
  have hs : replay i = true := by
    change i < 37 at hi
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
    · exact ok22
    · exact ok23
    · exact ok24
    · exact ok25
    · exact ok26
    · exact ok27
    · exact ok28
    · exact ok29
    · exact ok30
    · exact ok31
    · exact ok32
    · exact ok33
    · exact ok34
    · exact ok35
    · exact ok36
  unfold replay at hs
  rw [show survivor2Rows.getD i [] = survivor2Rows[i] by simp [List.getD,hi]] at hs
  exact checkFinish_sound hlp hr (by decide +kernel) hf hs

#print axioms complete2
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
