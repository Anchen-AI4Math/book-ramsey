module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G20
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data266887 : Trees := [
  ((266887,22097), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 12 9 51 false) .leaf),
  ((266887,26179), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((266887,26193), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,55,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.killDeg 17 9 53 false) .leaf),
  ((266887,29209), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.killDeg 7 9 51 false) .leaf),
  ((266887,29715), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,23,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.killDeg 2 9 21 false) .leaf),
  ((266887,528985), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 12 9 51 false) .leaf),
  ((266887,529491), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 12 9 51 false) .leaf),
  ((266887,533067), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((266887,533075), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((266887,533077), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((266887,533081), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,55,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.killDeg 17 9 53 false) .leaf),
  ((266887,533587), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,27,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,27,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,27,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,27,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.killDeg 2 9 20 false) .leaf),
  ((266887,536603), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,23,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.killDeg 2 9 21 false) .leaf)]
theorem done266887 : solved ⟨designs[26], ((Equiv.swap 16 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data266887.map Prod.fst) :=
  solved_of_valid (trees := data266887) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G20
