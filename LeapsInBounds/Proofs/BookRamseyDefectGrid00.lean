module
public import LeapsInBounds.Proofs.BookRamseyDefectGridCover
public import LeapsInBounds.Proofs.BookRamseyDefectPivot00
public import LeapsInBounds.Proofs.BookRamseyDefectPack000
public import LeapsInBounds.Proofs.BookRamseyDefectPack001
public import LeapsInBounds.Proofs.BookRamseyDefectPack002
public import LeapsInBounds.Proofs.BookRamseyDefectPack003
public import LeapsInBounds.Proofs.BookRamseyDefectPack004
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

namespace Grid.G00
open Duo.P00

def setup : Layout :=
  ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩
def pins : Pins setup :=
  ⟨2,4,by decide,by decide,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def tags0 : List (List Key) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[(18085,557147)],[],[],[],[]]
theorem row0 : Covered pins [1,1,0,1,1,0,2,0,0,0,1,0,0,0,0] right :=
  accept tags0 done18085 (by decide +kernel) (by decide +kernel)

def tags1 : List (List Key) := [[],[(19045,99374),(19045,82990),(19045,98862),(19045,99373)],[(19045,50222)],[],[],[],[(19045,99595),(19045,83211),(19045,99083),(19045,82699),(19045,99591),(19045,83207),(19045,99079)],[(19045,50443),(19045,49931),(19045,50439)],[(19045,102443),(19045,86059),(19045,102439)],[(19045,53291)],[(19045,197675),(19045,197163),(19045,197671)],[(19045,164907),(19045,148523),(19045,164395),(19045,164903)],[],[],[(19045,328719),(19045,328207)],[(19045,295951),(19045,279567),(19045,295439)],[(19045,589871)],[(19045,557103)]]
theorem row1 : Covered pins [1,1,0,2,0,0,1,1,0,0,1,0,0,0,0] right :=
  accept tags1 done19045 (by decide +kernel) (by decide +kernel)

def tags2 : List (List Key) := [[],[(18021,98862)],[],[],[],[],[(18021,99083),(18021,82699),(18021,99079)],[(18021,49931)],[(18021,102443),(18021,86059),(18021,102439)],[(18021,53291)],[(18021,197163)],[(18021,164395)],[],[],[(18021,328207)],[(18021,295439)],[(18021,589871)],[(18021,557103)]]
theorem row2 : Covered pins [1,1,0,2,0,0,2,0,0,0,1,0,0,0,0] right :=
  accept tags2 done18021 (by decide +kernel) (by decide +kernel)

def tags3 : List (List Key) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem row3 : Covered pins [2,0,0,0,1,1,2,0,0,0,1,0,0,0,0] right :=
  accept tags3 (ts := []) (by intro z hz; contradiction) (by decide +kernel) (by decide +kernel)

def tags4 : List (List Key) := [[],[(19235,99405),(19235,83021),(19235,98893),(19235,82509),(19235,99373),(19235,82989),(19235,98861)],[(19235,50253),(19235,49741),(19235,50221)],[],[],[],[(19235,99591)],[],[(19235,102471),(19235,86087),(19235,102439)],[(19235,53319)],[(19235,197703),(19235,197191),(19235,197671)],[(19235,164935),(19235,148551),(19235,164423),(19235,164903)],[],[],[(19235,328719),(19235,328207)],[(19235,295951),(19235,279567),(19235,295439)],[(19235,589903),(19235,589871)],[(19235,557135),(19235,540751),(19235,557103)]]
theorem row4 : Covered pins [2,0,0,1,0,1,1,1,0,0,1,0,0,0,0] right :=
  accept tags4 done19235 (by decide +kernel) (by decide +kernel)

def tags5 : List (List Key) := [[],[(18211,98893),(18211,82509),(18211,98861)],[(18211,49741)],[],[],[],[],[],[(18211,102471),(18211,86087),(18211,102439)],[(18211,53319)],[(18211,197191)],[(18211,164423)],[],[],[(18211,328207)],[(18211,295439)],[(18211,589903),(18211,589871)],[(18211,557135),(18211,540751),(18211,557103)]]
theorem row5 : Covered pins [2,0,0,1,0,1,2,0,0,0,1,0,0,0,0] right :=
  accept tags5 done18211 (by decide +kernel) (by decide +kernel)

def tags6 : List (List Key) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem row6 : Covered pins [2,0,0,1,1,0,1,0,1,0,1,0,0,0,0] right :=
  accept tags6 (ts := []) (by intro z hz; contradiction) (by decide +kernel) (by decide +kernel)

def tags7 : List (List Key) := [[],[(22627,98861),(22627,82477)],[(22627,49709)],[],[],[],[(22627,99079),(22627,82695)],[(22627,49927)],[],[],[(22627,197159)],[(22627,164391)],[],[],[(22627,328207)],[(22627,295439),(22627,279055)],[(22627,589871)],[(22627,557103)]]
theorem row7 : Covered pins [2,0,0,2,0,0,0,1,1,0,1,0,0,0,0] right :=
  accept tags7 done22627 (by decide +kernel) (by decide +kernel)

def tags8 : List (List Key) := [[],[(21091,99373),(21091,82989),(21091,98861)],[(21091,50221)],[],[],[],[(21091,99591),(21091,83207),(21091,99079)],[(21091,50439)],[],[],[(21091,197671)],[(21091,164903)],[],[],[(21091,328719),(21091,328207)],[(21091,295951),(21091,279567),(21091,295439)],[(21091,589871)],[(21091,557103)]]
theorem row8 : Covered pins [2,0,0,2,0,0,1,0,1,0,1,0,0,0,0] right :=
  accept tags8 done21091 (by decide +kernel) (by decide +kernel)

def tags9 : List (List Key) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem row9 : Covered pins [2,1,0,0,1,0,1,0,0,1,1,0,0,0,0] right :=
  accept tags9 (ts := []) (by intro z hz; contradiction) (by decide +kernel) (by decide +kernel)

def tags10 : List (List Key) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem row10 : Covered pins [2,1,0,0,1,0,2,0,0,0,0,0,0,1,0] right :=
  accept tags10 (ts := []) (by intro z hz; contradiction) (by decide +kernel) (by decide +kernel)

def tags11 : List (List Key) := [[],[(26663,98893),(26663,82509),(26663,98861)],[(26663,49741)],[],[],[],[(26663,99083),(26663,82699),(26663,99079)],[(26663,49931)],[(26663,102475),(26663,86091),(26663,102443),(26663,102471)],[(26663,53323)],[(26663,197195),(26663,197163),(26663,197191)],[(26663,164427),(26663,148043),(26663,164395),(26663,164423)],[],[],[(26663,328207)],[(26663,295439)],[(26663,589903)],[(26663,557135)]]
theorem row11 : Covered pins [2,1,0,1,0,0,0,1,0,1,1,0,0,0,0] right :=
  accept tags11 done26663 (by decide +kernel) (by decide +kernel)

def tags12 : List (List Key) := [[],[(25127,99405),(25127,83021),(25127,98893),(25127,99373)],[(25127,50253)],[],[],[],[(25127,99595),(25127,83211),(25127,99083),(25127,99591)],[(25127,50443)],[(25127,102475),(25127,86091),(25127,102443),(25127,102471)],[(25127,53323)],[(25127,197707),(25127,197195),(25127,197675),(25127,197703)],[(25127,164939),(25127,148555),(25127,164427),(25127,164907),(25127,164935)],[],[],[(25127,328719)],[(25127,295951)],[(25127,589903)],[(25127,557135)]]
theorem row12 : Covered pins [2,1,0,1,0,0,1,0,0,1,1,0,0,0,0] right :=
  accept tags12 done25127 (by decide +kernel) (by decide +kernel)

def tags13 : List (List Key) := [[],[(264743,83021),(264743,82509),(264743,82989)],[(264743,50253),(264743,49741),(264743,50221)],[],[],[],[(264743,83211),(264743,82699),(264743,83207)],[(264743,50443),(264743,49931),(264743,50439)],[(264743,86091),(264743,86059),(264743,86087)],[(264743,53323),(264743,53291),(264743,53319)],[(264743,197707),(264743,197195),(264743,197675),(264743,197703)],[(264743,148555),(264743,148043),(264743,148523),(264743,148551)],[],[],[],[],[(264743,589903)],[(264743,540751)]]
theorem row13 : Covered pins [2,1,0,1,0,0,1,1,0,0,0,0,0,1,0] right :=
  accept tags13 done264743 (by decide +kernel) (by decide +kernel)

def tags14 : List (List Key) := [[],[(263719,82509)],[(263719,49741)],[],[],[],[(263719,82699)],[(263719,49931)],[(263719,86091),(263719,86059),(263719,86087)],[(263719,53323),(263719,53291),(263719,53319)],[(263719,197195)],[(263719,148043)],[],[],[],[],[(263719,589903)],[(263719,540751)]]
theorem row14 : Covered pins [2,1,0,1,0,0,2,0,0,0,0,0,0,1,0] right :=
  accept tags14 done263719 (by decide +kernel) (by decide +kernel)

def tags15 : List (List Key) := [[(524967,50265)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem row15 : Covered pins [2,1,0,1,1,0,1,0,0,0,0,0,0,0,1] right :=
  accept tags15 done524967 (by decide +kernel) (by decide +kernel)

def tags16 : List (List Key) := [[],[(526439,82477)],[(526439,49709)],[],[],[],[(526439,82699),(526439,82695)],[(526439,49931),(526439,49927)],[(526439,86059)],[(526439,53291)],[(526439,197163)],[(526439,148011)],[],[],[(526439,328207)],[(526439,279055)],[],[]]
theorem row16 : Covered pins [2,1,0,2,0,0,0,1,0,0,0,0,0,0,1] right :=
  accept tags16 done526439 (by decide +kernel) (by decide +kernel)

def tags17 : List (List Key) := [[],[(524903,82989)],[(524903,50221)],[],[],[],[(524903,83211),(524903,82699),(524903,83207)],[(524903,50443),(524903,49931),(524903,50439)],[(524903,86059)],[(524903,53291)],[(524903,197675)],[(524903,148523)],[],[],[(524903,328719)],[(524903,279567)],[],[]]
theorem row17 : Covered pins [2,1,0,2,0,0,1,0,0,0,0,0,0,0,1] right :=
  accept tags17 done524903 (by decide +kernel) (by decide +kernel)

theorem complete (v : Counts) (hv : v ∈ left) : Covered pins v right := by
  simp only [left,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17

theorem exclude {A : Fin 25 → Fin 25 → ℤ}
    (a : Fin 5 ≃ {u // u ∈ lowVertices A})
    (b : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot designs[0].model A a b := by
  intro h
  obtain ⟨x,y⟩ := Duo.P00.cover h
  apply closed pins left right complete h
  · rw [show pivot setup = 4 by decide +kernel]
    exact x
  · rw [show partner setup = 7 by decide +kernel]
    exact y
#print axioms exclude
end Grid.G00

end Five.Dual
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
