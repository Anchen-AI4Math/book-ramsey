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
  [[.cut [11,12],
    .cut [11,12],
    .cut [13,8],
    .cut [13,8]],
   [],
   [.cut [13,7,8]],
   [],
   [],
   [.cut [14,20,7],
    .cut [10,16,7],
    .cut [10,13,7],
    .cut [10,7]],
   [.cut [9,10],
    .cut [9,10],
    .combo ⟨[(18,false),(20,true),(21,false),(21,false),(21,false)],[(9,true)],[[14,21,8],[14,21,8],[9,14,15,8],[9,14,15,8],[10,13,18,21],[11,12,17,21],[11,12,17,21],[14,18,21,8],[9,10,13,21,7],[9,10,13,21,7],[9,15,16,19,20],[11,12,17,18,20,21]]⟩ [9,9],
    .combo ⟨[(13,false),(14,false)],[(9,false)],[[10,13,19],[10,14,16],[11,12,13],[11,12,14],[13,14,8],[13,14,21,8]]⟩ []],
   [],
   [],
   [.cut [11,12],
    .cut [11,12],
    .full 0 false,
    .cut [12,15,17]],
   [.cut [10,12],
    .cut [10,12],
    .cut [13,15,18],
    .cut [13,15,18]],
   [.cut [10,12],
    .cut [10,12],
    .cut [10,16,7],
    .cut [18,8]],
   [],
   [.cut [10,7,8]],
   [.cut [10,12],
    .cut [10,12],
    .cut [15,17],
    .cut [12,17]],
   [.cut [14,20,7],
    .cut [16,19,7],
    .cut [10,14,15],
    .cut [16,7]],
   [.combo ⟨[(16,true),(19,true)],[(17,true)],[[13,16,18,19,20],[15,16,19,21,7]]⟩ [],
    .cut [14,15,17],
    .cut [11,21],
    .cut [14,15,17]],
   [.combo ⟨[],[(9,false),(9,true)],[[9,16,19,7,8]]⟩ [9],
    .cut [11,17],
    .cut [15,17],
    .cut [11,17]],
   [.cut [10,12],
    .cut [10,12],
    .cut [10,16,7],
    .cut [12,18]],
   [.cut [10,12],
    .cut [10,12],
    .cut [10,16,7],
    .cut [10,16,7]],
   [.cut [9,15,17,18],
    .cut [9,10,16],
    .cut [9,15,16],
    .combo ⟨[(21,false),(21,true)],[],[[19,21,8],[9,11,13,21],[9,17,18,21],[9,20,21,7],[10,15,16,21],[12,14,21,8]]⟩ []],
   [],
   [.cut [10,13,15],
    .cut [16,7],
    .cut [13,20,7],
    .cut [9,13,7]],
   [.cut [10,15,18],
    .cut [16,7],
    .cut [10,14,15],
    .cut [10,14,15]],
   [.cut [10,12,8],
    .cut [13,15,17],
    .cut [12,21],
    .cut [13,15,17]],
   [.cut [10,15,18],
    .cut [13,15,7],
    .cut [12,21],
    .cut [10,20,7]],
   [],
   [.combo ⟨[(10,true),(11,false),(11,true),(12,false),(12,false),(12,true),(12,true),(16,true),(17,true),(18,true),(21,false),(21,true),(21,true)],[(14,false),(19,false),(19,true),(20,false)],[[9,11,12],[9,11,13],[9,11,13],[9,16,7],[13,20,21],[17,18,20],[9,11,18,21],[9,11,18,21],[9,11,18,21],[10,11,15,18],[10,12,15,21],[9,12,16,17,20],[9,12,16,17,21],[9,12,16,17,21],[9,12,16,17,21],[9,12,16,17,8],[12,13,17,20,8],[12,13,17,20,8],[9,11,12,16,17,18],[9,11,12,16,17,18],[10,12,15,16,17,21],[9,12,14,16,19,7,8]]⟩ [9,9,14,19],
    .cut [11,18],
    .cut [10,14,15],
    .cut [11,18]],
   [.cut [13,8]]]

private def replay (i : ℕ) : Bool :=
  checkFinish twelve[3] survivor3Full
    (fun j => (survivor3Rows.getD i []).getD j.val 0) (witnesses.getD i [])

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

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem complete3 (hlp : ClosedFull a twelve[3] survivor3Full)
    (hr : Reduced a b twelve[3]) {z : List ℕ} (hz : z ∈ survivor3Rows)
    (hf : ∀ i, Represents b i (z.getD i.val 0)) : False := by
  obtain ⟨i,hi,hz⟩ := List.mem_iff_getElem.mp hz
  subst z
  have hs : replay i = true := by
    change i < 29 at hi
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
  unfold replay at hs
  rw [show survivor3Rows.getD i [] = survivor3Rows[i] by simp [List.getD,hi]] at hs
  exact checkFinish_sound hlp hr (by decide +kernel) hf hs

#print axioms complete3
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
