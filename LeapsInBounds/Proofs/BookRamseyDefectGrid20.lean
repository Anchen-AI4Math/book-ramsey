module
public import LeapsInBounds.Proofs.BookRamseyDefectGridCover
public import LeapsInBounds.Proofs.BookRamseyDefectPivot20
public import LeapsInBounds.Proofs.BookRamseyDefectPack200
public import LeapsInBounds.Proofs.BookRamseyDefectPack201
public import LeapsInBounds.Proofs.BookRamseyDefectPack202
public import LeapsInBounds.Proofs.BookRamseyDefectPack203
public import LeapsInBounds.Proofs.BookRamseyDefectPack204
public import LeapsInBounds.Proofs.WeightedEdgeCover
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Dual
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768


open WeightedEdgeCover

namespace Grid.G20
open Duo.P20

def setup : Layout :=
  ⟨designs[26], ((Equiv.swap 16 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩
def pins : Pins setup :=
  ⟨9,10,by decide,by decide,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def tags0 : List (List Key) := [[(21189,42578),(21189,26194),(21189,38482),(21189,42577)],[(21189,45594),(21189,29210),(21189,45590),(21189,45593)],[(21189,533082),(21189,528986),(21189,533078),(21189,533081)],[(21189,42563)],[(21189,46099),(21189,29715)],[(21189,45587)],[(21189,271891),(21189,267795)],[(21189,533587),(21189,529491)],[(21189,533075)],[(21189,45579)],[(21189,533067)],[(21189,536603),(21189,536599)]]
theorem row0 : Covered pins [1,1,0,1,1,1,0,1,1,0,0,0,0] right :=
  accept tags0 done21189 (by decide +kernel) (by decide +kernel)

def tags1 : List (List Key) := [[(28757,38498),(28757,22114),(28757,38482),(28757,38497)],[(28757,45610),(28757,29226),(28757,45594),(28757,45606),(28757,45609)],[(28757,529002),(28757,528986),(28757,528998),(28757,529001)],[(28757,38467)],[(28757,46115)],[(28757,45603)],[(28757,267811),(28757,267795)],[(28757,529507)],[(28757,528995)],[(28757,45579)],[(28757,528971)],[(28757,536619)]]
theorem row1 : Covered pins [1,1,1,1,0,0,0,2,1,0,0,0,0] right :=
  accept tags1 done28757 (by decide +kernel) (by decide +kernel)

def tags2 : List (List Key) := [[(266837,26210),(266837,22114),(266837,26194),(266837,26209)],[(266837,29226),(266837,29210),(266837,29222),(266837,29225)],[(266837,533098),(266837,529002),(266837,533082),(266837,533094),(266837,533097)],[(266837,26179)],[(266837,29731),(266837,29715)],[(266837,29219)],[(266837,271907)],[(266837,533603),(266837,529507),(266837,533587)],[(266837,533091)],[(266837,29195)],[(266837,533067)],[(266837,536619),(266837,536603),(266837,536615)]]
theorem row2 : Covered pins [1,1,1,1,0,1,0,1,0,0,0,1,0] right :=
  accept tags2 done266837 (by decide +kernel) (by decide +kernel)

def tags3 : List (List Key) := [[(21187,42577)],[(21187,45589)],[(21187,533077)],[],[(21187,46099)],[],[(21187,271891)],[(21187,533587)],[],[],[],[(21187,536599)]]
theorem row3 : Covered pins [2,0,0,1,1,1,0,1,1,0,0,0,0] right :=
  accept tags3 done21187 (by decide +kernel) (by decide +kernel)

def tags4 : List (List Key) := [[(28755,38497)],[(28755,45605)],[(28755,528997)],[],[],[],[(28755,267811)],[],[],[],[],[]]
theorem row4 : Covered pins [2,0,1,1,0,0,0,2,1,0,0,0,0] right :=
  accept tags4 done28755 (by decide +kernel) (by decide +kernel)

def tags5 : List (List Key) := [[(266835,26209)],[(266835,29221)],[(266835,533093)],[],[(266835,29731)],[],[],[(266835,533603)],[],[],[],[(266835,536615)]]
theorem row5 : Covered pins [2,0,1,1,0,1,0,1,0,0,0,1,0] right :=
  accept tags5 done266835 (by decide +kernel) (by decide +kernel)

def tags6 : List (List Key) := [[(28807,38481),(28807,22097)],[(28807,45593)],[(28807,528985),(28807,528981)],[(28807,38467)],[],[],[(28807,267795)],[(28807,529491)],[(28807,528979)],[],[(28807,528971)],[]]
theorem row6 : Covered pins [2,1,0,0,1,0,0,2,1,0,0,0,0] right :=
  accept tags6 done28807 (by decide +kernel) (by decide +kernel)

def tags7 : List (List Key) := [[(266887,26193),(266887,22097)],[(266887,29209)],[(266887,533081),(266887,528985),(266887,533077)],[(266887,26179)],[(266887,29715)],[],[],[(266887,533587),(266887,529491)],[(266887,533075)],[],[(266887,533067)],[(266887,536603)]]
theorem row7 : Covered pins [2,1,0,0,1,1,0,1,0,0,0,1,0] right :=
  accept tags7 done266887 (by decide +kernel) (by decide +kernel)

def tags8 : List (List Key) := [[(28743,38481)],[(28743,45593)],[(28743,528985)],[],[],[],[(28743,267795)],[],[],[],[],[]]
theorem row8 : Covered pins [2,1,0,1,0,0,0,2,1,0,0,0,0] right :=
  accept tags8 done28743 (by decide +kernel) (by decide +kernel)

def tags9 : List (List Key) := [[(266823,26193)],[(266823,29209)],[(266823,533081)],[],[(266823,29715)],[],[],[(266823,533587)],[],[],[],[(266823,536603)]]
theorem row9 : Covered pins [2,1,0,1,0,1,0,1,0,0,0,1,0] right :=
  accept tags9 done266823 (by decide +kernel) (by decide +kernel)

def tags10 : List (List Key) := [[(528583,26193),(528583,22097)],[(528583,29209),(528583,29205)],[(528583,533081)],[(528583,26179)],[(528583,29715)],[(528583,29203)],[(528583,271891),(528583,267795)],[],[],[(528583,29195)],[],[]]
theorem row10 : Covered pins [2,1,0,1,1,0,0,1,0,0,0,0,1] right :=
  accept tags10 done528583 (by decide +kernel) (by decide +kernel)

def tags11 : List (List Key) := [[(274455,22113),(274455,22097)],[(274455,29225)],[(274455,529001),(274455,528985),(274455,528997)],[(274455,22083)],[],[],[],[(274455,529507)],[(274455,528995)],[],[(274455,528971)],[]]
theorem row11 : Covered pins [2,1,1,0,0,0,0,2,0,0,0,1,0] right :=
  accept tags11 done274455 (by decide +kernel) (by decide +kernel)

theorem complete (v : Counts) (hv : v ∈ left) : Covered pins v right := by
  simp only [left,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11

theorem exclude {A : Fin 25 → Fin 25 → ℤ}
    (a : Fin 5 ≃ {u // u ∈ lowVertices A})
    (b : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot designs[26].model A a b := by
  intro h
  obtain ⟨x,y⟩ := Duo.P20.cover h
  apply closed pins left right complete h
  · rw [show pivot setup = 16 by decide +kernel]
    exact x
  · rw [show partner setup = 17 by decide +kernel]
    exact y
#print axioms exclude
end Grid.G20

end Five.Dual
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
