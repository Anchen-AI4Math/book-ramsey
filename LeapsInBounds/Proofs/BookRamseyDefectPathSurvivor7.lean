module
public import LeapsInBounds.Proofs.BookRamseyDefectPathSlack

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

local instance : NeZero p.n := ⟨by decide⟩

/-- Tables in the original order of the projected AC leaves. -/
def survivor7Rows : List (List ℕ) :=
  [[4866,2245,3338,1636,4352,648,4362,5154,597,2345,140,518,209],
   [4866,3141,2442,740,4352,1544,4362,5132,597,2345,162,518,209],
   [4866,3141,2442,1636,4352,648,4362,5156,597,2345,138,518,209],
   [5634,901,3146,2468,4352,584,4388,5130,602,2339,133,524,209],
   [4866,2245,3338,1636,4608,392,4362,5154,613,2329,140,518,209],
   [4866,3141,2442,740,4608,1288,4362,5132,613,2329,162,518,209]]

private def witnesses : List (List Dual) :=
  [[⟨[],[],[[9,13,15]]⟩,
    ⟨[],[],[[9,13,15]]⟩,
    ⟨[],[],[[12,14,19]]⟩,
    ⟨[(19,false)],[(9,true)],[[10,11,12,19],[13,19,7],[12,14,19],[16,19,21]]⟩,
    ⟨[(19,false)],[(9,true)],[[10,11,12,19],[13,19,8],[12,14,19],[16,19,21]]⟩,
    ⟨[],[],[[12,14,19]]⟩,
    ⟨[],[],[[9,13,15]]⟩,
    ⟨[],[],[[9,13,15]]⟩],
   [⟨[],[],[[10,20,8]]⟩,
    ⟨[(12,true)],[],[[11,12,15,16],[12,17,21,7],[12,14,18],[12,14,19],[12,20,7,8]]⟩,
    ⟨[],[],[[11,12]]⟩,
    ⟨[],[],[[11,12]]⟩,
    ⟨[(12,true)],[],[[11,12,15,16],[12,17,21,8],[12,14,18],[12,14,19],[12,20,8,7]]⟩,
    ⟨[],[],[[10,20,7]]⟩],
   [⟨[],[],[[9,13,15]]⟩,
    ⟨[],[],[[9,13,15]]⟩,
    ⟨[],[],[[10,20,7]]⟩,
    ⟨[],[],[[10,12,7]]⟩,
    ⟨[],[],[[10,12,8]]⟩,
    ⟨[],[],[[10,12,7]]⟩,
    ⟨[],[],[[9,13,15]]⟩,
    ⟨[],[],[[9,13,15]]⟩],
   [⟨[],[],[[14,20,7]]⟩,
    ⟨[],[],[[9,16,7]]⟩,
    ⟨[],[],[[11,14,7]]⟩,
    ⟨[],[],[[11,14,7]]⟩,
    ⟨[],[],[[11,14,8]]⟩,
    ⟨[],[],[[9,16,7]]⟩,
    ⟨[],[],[[9,16,8]]⟩,
    ⟨[],[],[[14,20,8]]⟩],
   [⟨[],[],[[9,13,21]]⟩,
    ⟨[],[],[[9,13,20]]⟩,
    ⟨[],[],[[10,20,7]]⟩,
    ⟨[(19,false)],[(9,true)],[[10,11,12,19],[13,19,7],[11,12,14,19],[16,19,21]]⟩,
    ⟨[(19,false)],[(9,true)],[[10,11,12,19],[13,19,8],[11,12,14,19],[16,19,21]]⟩,
    ⟨[],[],[[12,17,7]]⟩,
    ⟨[],[],[[9,13,20]]⟩,
    ⟨[],[],[[9,13,21]]⟩],
   [⟨[],[],[[10,20,8]]⟩,
    ⟨[(15,true),(21,true)],[],[[15,16,19,21],[9,15,17,18,20,21]]⟩,
    ⟨[],[],[[11,12]]⟩,
    ⟨[],[],[[11,12]]⟩,
    ⟨[(15,true),(21,true)],[],[[15,16,19,21],[9,15,17,18,20,21]]⟩,
    ⟨[],[],[[10,20,7]]⟩]]

private def replay (i : ℕ) : Bool :=
  checkDual twelve[7] (fun j => (survivor7Rows.getD i []).getD j.val 0) (witnesses.getD i [])

private theorem ok0 : replay 0 = true := by decide +kernel
private theorem ok1 : replay 1 = true := by decide +kernel
private theorem ok2 : replay 2 = true := by decide +kernel
private theorem ok3 : replay 3 = true := by decide +kernel
private theorem ok4 : replay 4 = true := by decide +kernel
private theorem ok5 : replay 5 = true := by decide +kernel

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem survivor7 (hr : Reduced a b twelve[7]) {z : List ℕ} (hz : z ∈ survivor7Rows)
    (hf : ∀ i, Represents b i (z.getD i.val 0)) : False := by
  obtain ⟨i,hi,hz⟩ := List.mem_iff_getElem.mp hz
  subst z
  have hs : replay i = true := by
    change i < 6 at hi
    interval_cases i
    · exact ok0
    · exact ok1
    · exact ok2
    · exact ok3
    · exact ok4
    · exact ok5
  unfold replay at hs
  rw [show survivor7Rows.getD i [] = survivor7Rows[i] by simp [List.getD,hi]] at hs
  exact checkDual_sound hr (by decide +kernel) hf hs

#print axioms survivor7
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
