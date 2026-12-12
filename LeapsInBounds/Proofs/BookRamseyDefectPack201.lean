module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G20
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data21189 : Trees := [
  ((21189,26194), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((21189,29210), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((21189,29715), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((21189,38482), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,27,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.branch 10 14 (CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.branch 2 3 (CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,19,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,19,false)]) <|
  CertTree.step (.killDeg 6 9 19 false) .leaf) (CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,19,false)]) <|
  CertTree.step (.killDeg 6 9 19 false) .leaf)) (CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,77,false)]) <|
  CertTree.step (.killDeg 14 9 17 false) .leaf)),
  ((21189,42563), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((21189,42577), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,0,119,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,37,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,123,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,74,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.branch 7 13 (CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,23,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,1,31,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,115,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.killDeg 6 9 83 false) .leaf) (CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,95,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf)),
  ((21189,42578), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,123,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,0,61,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,94,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,109,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,110,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,2,46,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,2,77,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,61,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,61,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,2,76,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,45,false)]) <|
  CertTree.step (.killDeg 10 9 30 false) .leaf),
  ((21189,45579), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((21189,45587), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((21189,45590), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((21189,45593), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.branch 1 7 (CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,2,55,false)]) <|
  CertTree.step (.killDeg 7 9 91 false) .leaf) (CertTree.branch 1 9 (CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,23,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,115,false)]) <|
  CertTree.step (.killDeg 0 9 42 false) .leaf) (CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.killDeg 12 9 19 false) .leaf))),
  ((21189,45594), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,108,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,95,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.killDeg 12 9 95 false) .leaf),
  ((21189,46099), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,81,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,1,81,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,5,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,27,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,74,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,112,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.branch 12 15 (CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 2 [(9,9,false,1,17,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 12 9 83 false) .leaf) (CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 12 9 83 false) .leaf)),
  ((21189,267795), CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 17 9 23 false) .leaf),
  ((21189,271891), CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 17 9 23 false) .leaf),
  ((21189,528986), CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,0,83,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.killDeg 16 9 19 false) .leaf),
  ((21189,529491), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 12 9 83 false) .leaf),
  ((21189,533067), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((21189,533075), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((21189,533078), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((21189,533081), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,90,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.killDeg 4 9 19 false) .leaf),
  ((21189,533082), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,37,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,0,61,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,1,114,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((21189,533587), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,91,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 2 [(9,9,false,2,90,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.killDeg 16 9 90 false) .leaf),
  ((21189,536599), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((21189,536603), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,24,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,5,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,108,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,0,74,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,122,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.branch 1 3 (CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,61,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf) (CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 6 9 51 false) .leaf))]
theorem done21189 : solved ⟨designs[26], ((Equiv.swap 16 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data21189.map Prod.fst) :=
  solved_of_valid (trees := data21189) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G20
