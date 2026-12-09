import RamseySharedCNF

namespace RamseyCNF

open Std.Sat

def canonicalEdge (u v : Nat) : GraphAtom Nat :=
  if u ≤ v then .edge u v else .edge v u

/-- The numbered tape has one shared triangle variable per sorted triple
and per color. The spine is already in ascending order in the archive. -/
def canonicalPage (color : Bool) (u v w : Nat) : GraphAtom Nat :=
  if w < u then .triangle color w u v
  else if w < v then .triangle color u w v
  else .triangle color u v w

def canonicalPageInputs (vertices : List Nat) (color : Bool) (u v : Nat) : List (GraphAtom Nat) :=
  (thirdVertices vertices u v).map (canonicalPage color u v)

def canonicalDegreeInputs (vertices : List Nat) (u : Nat) : List (Literal (GraphAtom Nat)) :=
  (otherVertices vertices u).map (fun v => (canonicalEdge u v,true))

theorem canonicalEdge_eval (vs : List Nat) (red : Nat → Nat → Bool)
    (symm : ∀ u v, red u v = red v u) (u v : Nat) :
    graphAssignment vs red (canonicalEdge u v) = red u v := by
  unfold canonicalEdge
  split
  · rfl
  · exact symm v u

theorem canonicalPage_eval (vs : List Nat) (red : Nat → Nat → Bool)
    (symm : ∀ u v, red u v = red v u) (color : Bool) (u v w : Nat) :
    graphAssignment vs red (canonicalPage color u v w) =
      graphAssignment vs red (.triangle color u v w) := by
  unfold canonicalPage
  split
  · simp only [graphAssignment, symm w u, symm w v, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  · split
    · simp only [graphAssignment, symm w v, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
    · rfl

theorem canonicalPageCount (vs : List Nat) (red : Nat → Nat → Bool)
    (symm : ∀ u v, red u v = red v u) (color : Bool) (u v : Nat) :
    trueCount (graphAssignment vs red) ((canonicalPageInputs vs color u v).map (·,true)) =
      trueCount (graphAssignment vs red) ((graphPageInputs vs color u v).map (·,true)) := by
  simp [trueCount, canonicalPageInputs, graphPageInputs, List.countP_map, Function.comp_def,
    literalTrue, canonicalPage_eval vs red symm]

theorem canonicalDegreeCount (vs : List Nat) (red : Nat → Nat → Bool)
    (symm : ∀ u v, red u v = red v u) (u : Nat) :
    trueCount (graphAssignment vs red) (canonicalDegreeInputs vs u) =
      trueCount (graphAssignment vs red) (graphDegreeInputs vs u) := by
  simp [trueCount, canonicalDegreeInputs, graphDegreeInputs, List.countP_map, Function.comp_def,
    literalTrue, canonicalEdge_eval vs red symm, graphAssignment]

theorem canonicalPageUpper_condition (vs : List Nat) (red : Nat → Nat → Bool)
    (symm : ∀ u v, red u v = red v u) (color : Bool) (u v cap : Nat)
    (bound : trueCount (graphAssignment vs red) ((graphPageInputs vs color u v).map (·,true)) ≤ cap) :
    (ModelBlock.upper ((canonicalPageInputs vs color u v).map (·,true)) cap).condition
      (graphAssignment vs red) := by
  change trueCount _ _ ≤ cap
  rwa [canonicalPageCount vs red symm]

theorem canonicalDegreeLower_condition (vs : List Nat) (red : Nat → Nat → Bool)
    (symm : ∀ u v, red u v = red v u) (u : Nat)
    (size : (otherVertices vs u).length = 24)
    (bound : 7 ≤ trueCount (graphAssignment vs red) (graphDegreeInputs vs u)) :
    (ModelBlock.upper ((canonicalDegreeInputs vs u).map negate) 17).condition
      (graphAssignment vs red) := by
  have total := trueCount_negated_add (graphAssignment vs red) (canonicalDegreeInputs vs u)
  rw [canonicalDegreeCount vs red symm] at total
  have length : (canonicalDegreeInputs vs u).length = 24 := by
    simpa [canonicalDegreeInputs] using size
  change trueCount _ _ ≤ 17
  omega

end RamseyCNF
