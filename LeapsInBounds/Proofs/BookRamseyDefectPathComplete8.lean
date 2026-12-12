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
  [[.cut [9,13,7],
    .cut [9,13,7],
    .cut [13,21,7],
    .cut [12,20,7],
    .cut [12,20,7],
    .cut [11,20,7]],
   [.cut [13,14,15],
    .cut [11,12,7],
    .cut [11,19,7],
    .cut [19,8],
    .cut [9,10,16],
    .cut [11,13,7],
    .cut [13,16,7],
    .cut [19,8],
    .cut [9,10,16],
    .cut [9,10,16],
    .cut [19,7],
    .cut [14,20,7],
    .cut [9,19,7],
    .cut [9,10,16],
    .cut [19,7],
    .cut [13,21,7],
    .cut [9,13,7],
    .cut [13,14,15]],
   [.cut [9,13,7],
    .cut [17,7],
    .cut [9,13,15],
    .cut [9,13,15],
    .cut [17,8],
    .cut [9,13,8]],
   [.cut [9,13,7],
    .cut [9,13,7],
    .cut [12,17],
    .cut [12,17],
    .cut [9,13,8],
    .cut [9,13,8]],
   [.cut [12,17],
    .cut [12,17],
    .cut [9,8],
    .combo ⟨[],[(15,false)],[[15,19,7],[9,15,20,8]]⟩ [15],
    .cut [11,15,17,7],
    .cut [12,17],
    .cut [12,17],
    .cut [10,11,12,16],
    .cut [10,11,12,15],
    .cut [10,11,12,15],
    .cut [10,11,12,16],
    .cut [12,17],
    .cut [12,17],
    .cut [11,15,17,8],
    .combo ⟨[],[(15,false)],[[15,19,8],[9,15,20,7]]⟩ [15],
    .cut [9,7],
    .cut [12,17],
    .cut [12,17]],
   [.cut [12,14,17],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [9,13,8],
    .cut [11,15,7],
    .cut [9,18,7],
    .cut [13,19,7],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [9,20,7],
    .cut [14,19,7],
    .cut [9,13,7],
    .cut [9,13,7],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [12,14,17]],
   [.cut [9,10],
    .cut [10,18],
    .cut [10,12],
    .cut [10,12],
    .cut [10,18],
    .cut [9,10]],
   [.cut [9,10],
    .cut [14,17,20],
    .cut [13,21,8],
    .cut [13,8],
    .cut [13,8],
    .cut [13,7],
    .cut [13,7],
    .cut [9,19,8],
    .cut [14,17,20],
    .cut [14,17,20],
    .cut [9,19,7],
    .cut [13,8],
    .cut [13,8],
    .cut [13,7],
    .cut [13,7],
    .cut [13,21,7],
    .cut [14,17,20],
    .cut [9,10]],
   [.cut [14,20,7],
    .cut [13,21,8],
    .cut [9,19,8],
    .cut [14,20,8],
    .cut [14,20,7],
    .cut [9,19,7],
    .cut [13,21,7],
    .cut [9,13,7]],
   [.cut [9,10],
    .cut [14,20,7],
    .cut [10,19,7],
    .cut [19,8],
    .cut [13,21,8],
    .cut [9,19,8],
    .cut [13,16,7],
    .cut [19,8],
    .cut [13,15,7],
    .cut [14,20,7],
    .cut [19,7],
    .cut [14,20,7],
    .cut [9,19,7],
    .cut [13,21,7],
    .cut [19,7],
    .cut [13,21,7],
    .cut [9,13,7],
    .cut [9,10]],
   [.cut [9,10],
    .cut [9,10],
    .cut [9,10],
    .cut [10,18],
    .cut [10,18],
    .cut [9,18,8],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [10,12],
    .cut [9,18,7],
    .cut [10,18],
    .cut [10,18],
    .cut [9,10],
    .cut [9,10],
    .cut [9,10]],
   [.cut [9,10],
    .cut [19,8],
    .cut [13,21,8],
    .cut [13,8],
    .cut [13,8],
    .cut [13,7],
    .cut [13,7],
    .cut [9,19,8],
    .cut [14,17,20],
    .cut [14,17,20],
    .cut [9,19,7],
    .cut [13,8],
    .cut [19,7],
    .cut [13,7],
    .cut [13,7],
    .cut [13,21,7],
    .cut [19,7],
    .cut [9,10]],
   [.cut [12,17],
    .cut [12,17],
    .cut [20,8],
    .full 0 true,
    .combo ⟨[(9,false),(10,false),(11,false),(13,false),(21,false)],[(12,false),(14,false)],[[9,10,11,13,15,21],[9,10,11,13,15,21]]⟩ [],
    .cut [12,17],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [11,12],
    .cut [12,17],
    .combo ⟨[(9,false),(10,false),(11,false),(13,false),(21,false)],[(12,false),(14,false)],[[9,10,11,13,15,21],[9,10,11,13,15,21]]⟩ [],
    .full 0 false,
    .cut [20,7],
    .cut [12,17],
    .cut [12,17]],
   [.cut [12,14,17],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [9,13,8],
    .cut [12,14,19],
    .cut [12,14,19],
    .cut [9,20,8],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [9,20,7],
    .cut [12,14,19],
    .cut [12,14,19],
    .cut [9,13,7],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [12,14,17]],
   [.cut [20,8],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [11,14,7],
    .cut [11,14,19],
    .cut [13,20,7],
    .cut [9,20,8],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [9,20,7],
    .cut [14,19,7],
    .cut [11,14,19],
    .cut [9,13,7],
    .cut [12,14,17],
    .cut [12,14,17],
    .cut [20,7]]]

private def replay (i : ℕ) : Bool :=
  checkFinish twelve[8] survivor8Full
    (fun j => (survivor8Rows.getD i []).getD j.val 0) (witnesses.getD i [])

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

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem complete8 (hlp : ClosedFull a twelve[8] survivor8Full)
    (hr : Reduced a b twelve[8]) {z : List ℕ} (hz : z ∈ survivor8Rows)
    (hf : ∀ i, Represents b i (z.getD i.val 0)) : False := by
  obtain ⟨i,hi,hz⟩ := List.mem_iff_getElem.mp hz
  subst z
  have hs : replay i = true := by
    change i < 15 at hi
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
  unfold replay at hs
  rw [show survivor8Rows.getD i [] = survivor8Rows[i] by simp [List.getD,hi]] at hs
  exact checkFinish_sound hlp hr (by decide +kernel) hf hs

#print axioms complete8
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
