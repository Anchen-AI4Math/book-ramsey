module
public import LeapsInBounds.Proofs.BookRamseyDefectPathFifteen
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator
local instance : NeZero p.n := ⟨by decide⟩

def fullIdx (i : V) := (i.val + 6) % 15
def fullRow (z : List ℕ) (i j : V) : ℤ :=
  if (z.getD (fullIdx i) 0).testBit (fullIdx j) then 1 else 0

def survivor8Full : List (List ℕ) :=
  [[14594,1605,18634,9124,20992,1288,12550,21516,17001,2330,162,8709,209,18505,8596]]

def survivor6Full : List (List ℕ) :=
  [[13058,3141,18826,8932,20992,1288,12554,21516,16997,2329,162,8710,209,18505,8596],
   [13058,3141,18826,8932,20992,1288,20746,13324,16997,2329,162,8710,209,18569,8532],
   [5634,25477,3146,2468,12544,16968,4388,13322,16986,2339,16517,8716,209,2194,1314]]

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
