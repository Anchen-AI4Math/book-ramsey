module
public import LeapsInBounds.Proofs.BookRamseyDefectGridCover
public import LeapsInBounds.Proofs.BookRamseyDefectPivot23
public import LeapsInBounds.Proofs.BookRamseyDefectPack230
public import LeapsInBounds.Proofs.BookRamseyDefectPack231
public import LeapsInBounds.Proofs.BookRamseyDefectPack232
public import LeapsInBounds.Proofs.BookRamseyDefectPack233
public import LeapsInBounds.Proofs.BookRamseyDefectPack234
public import LeapsInBounds.Proofs.BookRamseyDefectPack235
public import LeapsInBounds.Proofs.BookRamseyDefectPack236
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

namespace Grid.G23
open Duo.P23

def setup : Layout :=
  ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩
def pins : Pins setup :=
  ⟨3,10,by decide,by decide,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def tags0 : List (List Key) := [[],[],[(18028,35553)],[],[(18028,43113)],[],[(18028,41637)],[],[],[(18028,43171),(18028,26787)],[(18028,41635),(18028,25251)],[(18028,43107),(18028,26723)],[(18028,41571)],[(18028,526443)],[],[(18028,524967)],[],[(18028,532527)]]
theorem row0 : Covered pins [0,1,1,0,2,0,2,0,0,1,0,0,0] right :=
  accept tags0 done18028 (by decide +kernel) (by decide +kernel)

def tags1 : List (List Key) := [[(19049,34532)],[(19049,42092)],[(19049,38114),(19049,21730),(19049,36066),(19049,37602),(19049,38113)],[(19049,34530)],[(19049,45162)],[(19049,42090)],[(19049,42150),(19049,25766),(19049,41638),(19049,25254),(19049,42149),(19049,25765),(19049,41637)],[(19049,42086),(19049,25702),(19049,41574),(19049,42085)],[(19049,525422)],[(19049,45219),(19049,28835),(19049,43171)],[(19049,42147),(19049,25763),(19049,41635)],[(19049,45155)],[(19049,42083)],[],[],[(19049,525479),(19049,524967)],[(19049,525415)],[(19049,532527)]]
theorem row1 : Covered pins [1,0,1,0,2,0,1,1,0,1,0,0,0] right :=
  accept tags1 done19049 (by decide +kernel) (by decide +kernel)

def tags2 : List (List Key) := [[],[],[(18025,35554)],[],[(18025,43114)],[],[(18025,41638),(18025,25254),(18025,41637)],[(18025,41574)],[],[(18025,43171),(18025,26787)],[(18025,41635)],[(18025,43107)],[],[],[],[(18025,524967)],[],[(18025,532527)]]
theorem row2 : Covered pins [1,0,1,0,2,0,2,0,0,1,0,0,0] right :=
  accept tags2 done18025 (by decide +kernel) (by decide +kernel)

def tags3 : List (List Key) := [[],[(18085,41580)],[(18085,35682),(18085,19298),(18085,35554),(18085,35681)],[(18085,34658)],[(18085,43114),(18085,26730),(18085,43113),(18085,26729)],[(18085,41578),(18085,25194),(18085,41577)],[(18085,41798),(18085,25414),(18085,41670),(18085,41766),(18085,41797)],[(18085,41574)],[(18085,524910)],[(18085,43331),(18085,26947),(18085,43203),(18085,26819),(18085,43299),(18085,26915),(18085,43171)],[(18085,41795),(18085,25411),(18085,41667),(18085,41763)],[(18085,43107),(18085,26723)],[(18085,41571)],[(18085,526443)],[(18085,524907)],[(18085,525127)],[],[(18085,532559),(18085,532527)]]
theorem row3 : Covered pins [1,1,0,0,1,1,2,0,0,1,0,0,0] right :=
  accept tags3 done18085 (by decide +kernel) (by decide +kernel)

def tags4 : List (List Key) := [[],[],[(18021,35554)],[],[(18021,43114),(18021,26730),(18021,43113)],[(18021,41578)],[(18021,41638)],[],[],[(18021,43171),(18021,26787)],[(18021,41635)],[(18021,43107)],[],[(18021,526443)],[],[],[],[(18021,532527)]]
theorem row4 : Covered pins [1,1,0,0,2,0,2,0,0,1,0,0,0] right :=
  accept tags4 done18021 (by decide +kernel) (by decide +kernel)

def tags5 : List (List Key) := [[(25133,34532)],[],[(25133,36066),(25133,19682),(25133,35554),(25133,19170),(25133,36065),(25133,19681),(25133,35553)],[(25133,34530),(25133,18146),(25133,34529)],[(25133,43114)],[(25133,42090)],[(25133,42182),(25133,25798),(25133,41670),(25133,42150),(25133,42181)],[(25133,42086)],[(25133,525422)],[(25133,43203),(25133,26819),(25133,43171)],[(25133,42179),(25133,25795),(25133,41667),(25133,42147)],[(25133,43107)],[(25133,42083)],[(25133,526443)],[(25133,525419)],[(25133,525511),(25133,524999),(25133,525479)],[(25133,525415)],[]]
theorem row5 : Covered pins [1,1,1,0,1,0,1,0,1,1,0,0,0] right :=
  accept tags5 done25133 (by decide +kernel) (by decide +kernel)

def tags6 : List (List Key) := [[(19107,34660),(19107,18276),(19107,34532)],[(19107,42092),(19107,25708),(19107,41580),(19107,25196)],[(19107,38241),(19107,21857),(19107,36193),(19107,37729),(19107,38113)],[(19107,34657)],[(19107,45161),(19107,28777),(19107,43113)],[(19107,42089),(19107,25705),(19107,41577)],[(19107,42309),(19107,25925),(19107,41797),(19107,25413),(19107,42181),(19107,25797),(19107,41669),(19107,42277),(19107,25893),(19107,41765),(19107,42149)],[(19107,42085),(19107,25701),(19107,41573)],[(19107,525421),(19107,524909)],[(19107,45379),(19107,28995),(19107,43331),(19107,45251),(19107,45347)],[(19107,42307),(19107,25923),(19107,41795),(19107,42179),(19107,42275)],[(19107,45155)],[(19107,42083)],[(19107,528491)],[(19107,525419)],[(19107,525639),(19107,525127),(19107,525511),(19107,525607)],[(19107,525415)],[(19107,532559),(19107,532527)]]
theorem row6 : Covered pins [2,0,0,0,1,1,1,1,0,1,0,0,0] right :=
  accept tags6 done19107 (by decide +kernel) (by decide +kernel)

def tags7 : List (List Key) := [[(18083,34660)],[(18083,41580),(18083,25196)],[(18083,35681)],[],[(18083,43113),(18083,26729)],[(18083,41577)],[(18083,41797),(18083,25413),(18083,41669),(18083,41765)],[(18083,41573)],[(18083,524909)],[(18083,43331),(18083,26947),(18083,43203),(18083,43299)],[(18083,41795)],[(18083,43107)],[],[(18083,526443)],[],[(18083,525127)],[],[(18083,532559),(18083,532527)]]
theorem row7 : Covered pins [2,0,0,0,1,1,2,0,0,1,0,0,0] right :=
  accept tags7 done18083 (by decide +kernel) (by decide +kernel)

def tags8 : List (List Key) := [[(19043,34532)],[(19043,42092),(19043,25708),(19043,41580)],[(19043,38113)],[],[(19043,45161)],[(19043,42089)],[(19043,42149),(19043,25765),(19043,41637)],[(19043,42085)],[(19043,525421)],[(19043,45219)],[(19043,42147)],[],[],[],[],[(19043,525479)],[],[(19043,532527)]]
theorem row8 : Covered pins [2,0,0,0,2,0,1,1,0,1,0,0,0] right :=
  accept tags8 done19043 (by decide +kernel) (by decide +kernel)

def tags9 : List (List Key) := [[],[(18019,41580)],[],[],[(18019,43113)],[],[(18019,41637)],[],[],[(18019,43171)],[],[],[],[],[],[],[],[(18019,532527)]]
theorem row9 : Covered pins [2,0,0,0,2,0,2,0,0,1,0,0,0] right :=
  accept tags9 done18019 (by decide +kernel) (by decide +kernel)

def tags10 : List (List Key) := [[(26667,34532),(26667,18148)],[(26667,41580)],[(26667,37601),(26667,21217),(26667,35553)],[(26667,34529),(26667,18145)],[],[],[(26667,41669),(26667,25285),(26667,41637)],[(26667,41573)],[(26667,524909)],[(26667,45251)],[(26667,41667)],[],[],[],[],[(26667,524999),(26667,524967)],[(26667,524903)],[]]
theorem row10 : Covered pins [2,0,1,0,1,0,0,1,1,1,0,0,0] right :=
  accept tags10 done26667 (by decide +kernel) (by decide +kernel)

def tags11 : List (List Key) := [[(25131,34532),(25131,18148)],[(25131,42092)],[(25131,36065),(25131,19681),(25131,35553)],[(25131,34529)],[],[],[(25131,42181),(25131,25797),(25131,41669),(25131,42149)],[(25131,42085)],[(25131,525421)],[(25131,43203)],[(25131,42179)],[],[],[],[],[(25131,525511),(25131,524999),(25131,525479)],[(25131,525415)],[]]
theorem row11 : Covered pins [2,0,1,0,1,0,1,0,1,1,0,0,0] right :=
  accept tags11 done25131 (by decide +kernel) (by decide +kernel)

def tags12 : List (List Key) := [[(25223,34660),(25223,18276),(25223,34532)],[(25223,42092),(25223,25708),(25223,41580)],[(25223,36193),(25223,19809),(25223,35681),(25223,19297),(25223,36065),(25223,19681),(25223,35553)],[(25223,34657),(25223,18273),(25223,34529)],[(25223,43113),(25223,26729)],[(25223,42089),(25223,25705),(25223,41577)],[(25223,42277)],[(25223,42085)],[(25223,525421),(25223,524909)],[(25223,43299)],[(25223,42275)],[(25223,43107)],[(25223,42083)],[(25223,526443)],[(25223,525419),(25223,524907)],[(25223,525607)],[(25223,525415)],[]]
theorem row12 : Covered pins [2,1,0,0,0,1,1,0,1,1,0,0,0] right :=
  accept tags12 done25223 (by decide +kernel) (by decide +kernel)

def tags13 : List (List Key) := [[(25127,34532)],[(25127,42092)],[(25127,36065),(25127,19681),(25127,35553)],[(25127,34529)],[(25127,43113)],[(25127,42089)],[(25127,42181)],[],[(25127,525421)],[(25127,43203)],[(25127,42179)],[],[],[(25127,526443)],[(25127,525419)],[(25127,525511)],[],[]]
theorem row13 : Covered pins [2,1,0,0,1,0,1,0,1,1,0,0,0] right :=
  accept tags13 done25127 (by decide +kernel) (by decide +kernel)

def tags14 : List (List Key) := [[(524847,18148)],[(524847,25708)],[(524847,19681),(524847,19169)],[(524847,18145)],[(524847,26729)],[(524847,25705)],[(524847,25797),(524847,25285),(524847,25765)],[(524847,25701)],[],[(524847,26819),(524847,26787)],[(524847,25795),(524847,25283),(524847,25763)],[(524847,26723)],[(524847,25699)],[],[],[],[],[]]
theorem row14 : Covered pins [2,1,1,0,1,0,1,0,0,0,0,0,1] right :=
  accept tags14 done524847 (by decide +kernel) (by decide +kernel)

theorem complete (v : Counts) (hv : v ∈ left) : Covered pins v right := by
  simp only [left,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

theorem exclude {A : Fin 25 → Fin 25 → ℤ}
    (a : Fin 5 ≃ {u // u ∈ lowVertices A})
    (b : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot designs[29].model A a b := by
  intro h
  obtain ⟨x,y⟩ := Duo.P23.cover h
  apply closed pins left right complete h
  · rw [show pivot setup = 4 by decide +kernel]
    exact x
  · rw [show partner setup = 17 by decide +kernel]
    exact y
#print axioms exclude
end Grid.G23

end Five.Dual
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
