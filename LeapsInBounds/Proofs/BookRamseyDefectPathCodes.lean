module
public import LeapsInBounds.Proofs.BookRamseyDefectPathSplit

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

/-- Masks are local to the six vertices in the order given by pos. -/
def sideA : List (List ℕ) :=
  [[4,16,9,36,2,8],[4,8,17,34,4,8],[2,1,24,36,4,8],[4,4,3,48,8,8]]
def sideB : List (List ℕ) := [16,4,10,36,1,8] :: sideA
def sideC : List (List ℕ) := [8,16,40,5,2,4] :: [8,8,48,3,4,4] :: sideA
def sideD : List (List ℕ) := [4,32,9,20,8,2] :: sideA
def sideE : List (List ℕ) := [[2,5,10,36,0,8]]
def sideF : List (List ℕ) := [4,40,9,6,0,2] :: [4,12,3,34,0,8] :: sideE

def sideGraphs (t : Choice) (i : I) : List (List ℕ) :=
  let mark := if i = l then t.2.1 else t.2.2
  if t.1 = 99847 then sideA
  else if t.1 = 107015 ∧ i = l then
    if mark = pos i 1 then sideF else sideE
  else if mark = pos i 0 then sideB
  else if mark = pos i 2 then sideC
  else sideD

def Matches (R : Six) (s : List ℕ) : Prop :=
  ∀ j k : Fin 6, R j k = if (s.getD j.val 0).testBit k.val then 1 else 0

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
