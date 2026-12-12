module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTight

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

local instance : NeZero p.n := ⟨by decide⟩

/-- Tables in the original order of the projected AC leaves. -/
def survivor5Rows : List (List ℕ) :=
  [[6404,5664,1609,2452,584,386,4372,4648,1129,2198,262,521,195],
   [5636,4896,2441,1236,776,2114,4392,4620,1110,2195,265,548,195],
   [7172,4880,2441,1636,194,776,4376,4628,1126,2218,265,517,195],
   [5636,6416,1225,2852,578,392,4372,4644,1130,2201,261,522,195],
   [5636,6416,2441,1636,578,392,4376,4644,1126,2201,265,518,195],
   [5380,6664,2641,1442,388,584,4388,6168,601,1318,521,134,195],
   [6660,4872,1425,1250,580,2312,4376,6156,614,1299,524,161,195],
   [5380,6408,2705,1634,324,648,4376,5156,595,2348,137,518,195],
   [5636,6408,2449,1634,580,392,4376,5156,614,2329,137,518,195],
   [5636,5384,2449,2722,580,328,4400,5132,614,2329,131,524,195],
   [6404,5640,1617,2466,388,584,4388,4632,1113,2214,262,521,195],
   [5636,6408,2449,1634,580,392,4376,4644,1126,2201,265,518,195]]

private def witnesses : List (List Augmented) :=
  [[(⟨[],[],[[9,12,15]]⟩,[]),
    (⟨[],[],[[11,13,20]]⟩,[]),
    (⟨[],[],[[9,12,15]]⟩,[]),
    (⟨[],[],[[9,20,7]]⟩,[])],
   [],
   [(⟨[],[],[[9,11,20]]⟩,[]),
    (⟨[],[],[[9,11,20]]⟩,[]),
    (⟨[],[],[[10,14,15]]⟩,[]),
    (⟨[],[],[[10,13,21]]⟩,[])],
   [(⟨[],[],[[9,11]]⟩,[]),
    (⟨[],[],[[9,11]]⟩,[]),
    (⟨[],[],[[11,21]]⟩,[]),
    (⟨[],[],[[11,14,8]]⟩,[])],
   [(⟨[],[],[[14,16,7]]⟩,[]),
    (⟨[],[],[[11,8]]⟩,[]),
    (⟨[],[],[[9,12,16]]⟩,[]),
    (⟨[],[],[[11,14]]⟩,[])],
   [(⟨[],[],[[9,15,18]]⟩,[]),
    (⟨[],[],[[14,15,7]]⟩,[]),
    (⟨[],[],[[9,15,18]]⟩,[]),
    (⟨[],[],[[14,17,19]]⟩,[])],
   [],
   [(⟨[],[],[[17,21]]⟩,[]),
    (⟨[],[],[[9,10,8]]⟩,[]),
    (⟨[],[],[[15,17]]⟩,[]),
    (⟨[],[],[[15,17]]⟩,[])],
   [(⟨[],[],[[10,15,18]]⟩,[]),
    (⟨[],[],[[17,20]]⟩,[]),
    (⟨[],[],[[10,20,7]]⟩,[]),
    (⟨[],[],[[17,8]]⟩,[])],
   [(⟨[],[],[[9,10,16]]⟩,[]),
    (⟨[],[],[[16,19,21]]⟩,[]),
    (⟨[],[],[[14,15,17]]⟩,[]),
    (⟨[],[],[[14,15,17]]⟩,[])],
   [(⟨[],[],[[9,13,15,19,7],[14,16,7],[20,7,8],[14,7,8]]⟩,[7]),
    (⟨[],[],[[10,16,20]]⟩,[]),
    (⟨[],[],[[9,13,15,19,7],[14,7,8],[10,20,7]]⟩,[7]),
    (⟨[],[],[[10,14,16]]⟩,[])],
   [(⟨[],[],[[14,16,7]]⟩,[]),
    (⟨[],[],[[9,16,20]]⟩,[]),
    (⟨[],[],[[10,20,7]]⟩,[]),
    (⟨[],[],[[10,14,15]]⟩,[])]]

private def replay (i : ℕ) : Bool :=
  checkTight twelve[5] (fun j => (survivor5Rows.getD i []).getD j.val 0) (witnesses.getD i [])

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

theorem survivor5 (hr : Reduced a b twelve[5]) {z : List ℕ} (hz : z ∈ survivor5Rows)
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
  rw [show survivor5Rows.getD i [] = survivor5Rows[i] by simp [List.getD,hi]] at hs
  exact checkTight_sound hr (by decide +kernel) hf hs

#print axioms survivor5
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
