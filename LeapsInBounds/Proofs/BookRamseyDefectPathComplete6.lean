module
public import LeapsInBounds.Proofs.BookRamseyDefectPathFinish
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables68

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 50000000
set_option maxRecDepth 16384

local instance : NeZero p.n := ⟨by decide⟩

private def witnesses : List (List Finish) :=
  [[.cut [13,7],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [13,8],
    .cut [13,8],
    .cut [13,7],
    .cut [13,7],
    .cut [12,14,19],
    .cut [13,15,7],
    .cut [9,18,7],
    .cut [12,14,19],
    .cut [13,8],
    .cut [13,8],
    .cut [13,7],
    .cut [13,7],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [13,8]],
   [.cut [13,7],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [13,8],
    .cut [13,8],
    .cut [13,7],
    .cut [13,7],
    .cut [10,20,7],
    .cut [11,15,19],
    .cut [11,15,19],
    .cut [14,19,7],
    .cut [13,8],
    .cut [13,8],
    .cut [13,7],
    .cut [13,7],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [13,8]],
   [.cut [9,11,15],
    .cut [13,15,7],
    .cut [11,20,8],
    .cut [11,13,7],
    .cut [17,7],
    .cut [11,15,16],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,15,16],
    .cut [17,8],
    .cut [11,13,8],
    .cut [11,20,7],
    .cut [11,20,7],
    .cut [9,11,15]],
   [.cut [13,14,15],
    .cut [9,11,16],
    .cut [19,7],
    .cut [11,14,20],
    .cut [11,12,7],
    .cut [9,11,16],
    .cut [19,7],
    .cut [13,15,7],
    .cut [11,15,7],
    .cut [10,12,7],
    .cut [9,16,7],
    .cut [19,8],
    .cut [9,11,16],
    .cut [10,13,7],
    .cut [11,14,20],
    .cut [19,8],
    .cut [9,11,16],
    .cut [13,14,15]],
   [.cut [14,17,20],
    .full 2 true,
    .cut [13,8],
    .cut [13,8],
    .cut [13,7],
    .cut [13,7],
    .full 2 false,
    .cut [14,17,20]],
   [.cut [14,20,7],
    .cut [9,16,7],
    .cut [14,20,7],
    .combo ⟨[(10,true),(15,false),(15,false),(16,false),(16,false),(19,true),(19,true),(19,true),(21,false),(21,true)],[(14,true),(20,false)],[[13,14,8],[9,10,18,21],[9,10,19,21],[10,12,17,21],[11,12,15,16],[11,12,15,16],[17,18,19,20],[17,18,19,20],[17,18,19,20],[9,11,15,16,21],[9,13,15,16,21],[9,13,15,16,21],[9,13,16,21,8],[9,14,15,16,7],[9,10,15,16,19,21],[9,10,15,16,19,21],[9,10,15,16,19,21]]⟩ [9,14],
    .combo ⟨[(10,true),(15,false),(15,false),(16,false),(16,false),(19,true),(19,true),(19,true),(21,false),(21,true)],[(14,true),(20,false)],[[13,14,7],[9,10,18,21],[9,10,19,21],[10,12,17,21],[11,12,15,16],[11,12,15,16],[17,18,19,20],[17,18,19,20],[17,18,19,20],[9,11,15,16,21],[9,13,15,16,21],[9,13,15,16,21],[9,13,16,21,7],[9,14,15,16,8],[9,10,15,16,19,21],[9,10,15,16,19,21],[9,10,15,16,19,21]]⟩ [9,14],
    .cut [9,16,7],
    .cut [13,15,7],
    .cut [13,15,7]],
   [.cut [13,14,7],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [9,13,21],
    .cut [9,13,20],
    .cut [10,20,7],
    .combo ⟨[(15,true),(17,true),(18,true),(20,true),(21,true)],[(16,true),(19,true)],[[9,15,17,18,20,21],[9,15,17,18,20,21]]⟩ [],
    .cut [10,20,7],
    .cut [9,14,8],
    .cut [9,14,7],
    .cut [9,14,7],
    .combo ⟨[(15,true),(17,true),(18,true),(20,true),(21,true)],[(16,true),(19,true)],[[9,15,17,18,20,21],[9,15,17,18,20,21]]⟩ [],
    .cut [14,19,7],
    .cut [9,13,20],
    .cut [9,13,21],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [9,10,7]],
   [.cut [12,17],
    .cut [12,17],
    .cut [11,20,8],
    .full 0 true,
    .full 1 true,
    .cut [12,17],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [12,17],
    .full 1 false,
    .full 0 false,
    .cut [11,20,7],
    .cut [12,17],
    .cut [12,17]],
   [.cut [11,19,20],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [14,15,19],
    .combo ⟨[(15,true),(17,true),(18,true),(20,true),(21,true)],[(16,true),(19,true)],[[9,15,17,18,20,21],[9,15,17,18,20,21]]⟩ [],
    .cut [10,20,7],
    .cut [11,15,19],
    .cut [11,15,19],
    .cut [9,14,7],
    .combo ⟨[(15,true),(17,true),(18,true),(20,true),(21,true)],[(16,true),(19,true)],[[9,15,17,18,20,21],[9,15,17,18,20,21]]⟩ [],
    .cut [14,15,19],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [11,14],
    .cut [11,19,20]],
   [.cut [10,11],
    .cut [10,11],
    .cut [10,11],
    .cut [11,8],
    .cut [11,8],
    .cut [12,17],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [12,17],
    .cut [11,7],
    .cut [11,7],
    .cut [10,11],
    .cut [10,11],
    .cut [10,11]],
   [.cut [10,11],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [11,14,7],
    .cut [11,14,19],
    .cut [13,20,7],
    .cut [10,15,20,8],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [10,15,20,7],
    .cut [10,15,7],
    .cut [11,14,19],
    .cut [13,19,7],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [10,11]],
   [.cut [12,14,17],
    .cut [12,14,17],
    .cut [9,11,15,16,7],
    .cut [12,14,19],
    .cut [12,14,19],
    .cut [9,11,15,16,8],
    .cut [12,14,17],
    .cut [12,14,17]]]

private def replay (i : ℕ) : Bool :=
  checkFinish twelve[6] survivor6Full
    (fun j => (survivor6Rows.getD i []).getD j.val 0) (witnesses.getD i [])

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

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem complete6 (hlp : ClosedFull a twelve[6] survivor6Full)
    (hr : Reduced a b twelve[6]) {z : List ℕ} (hz : z ∈ survivor6Rows)
    (hf : ∀ i, Represents b i (z.getD i.val 0)) : False := by
  obtain ⟨i,hi,hz⟩ := List.mem_iff_getElem.mp hz
  subst z
  have hs : replay i = true := by
    change i < 12 at hi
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
  unfold replay at hs
  rw [show survivor6Rows.getD i [] = survivor6Rows[i] by simp [List.getD,hi]] at hs
  exact checkFinish_sound hlp hr (by decide +kernel) hf hs

#print axioms complete6
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
