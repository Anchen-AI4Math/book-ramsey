module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data21131 : Trees := [
  ((21131,21829), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,2,113,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,71,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 0 9 63 false) .leaf),
  ((21131,25413), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((21131,25420), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21131,25797), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21131,25923), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,2,113,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.branch 4 12 (CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,81,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.branch 4 15 (CertTree.branch 1 4 (CertTree.branch 3 4 (CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,1,30,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 11 9 30 false) .leaf) (CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.killDeg 0 9 30 false) .leaf)) (CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 2 [(9,9,false,1,112,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 2 [(9,9,false,1,17,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,78,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.killDeg 17 9 48 false) .leaf)) (CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.killDeg 17 9 41 false) .leaf)) (CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.killDeg 17 9 48 false) .leaf)),
  ((21131,25925), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((21131,28757), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((21131,28764), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21131,37701), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21131,37708), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21131,38085), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21131,38211), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,71,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,1,70,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,0,82,false)]) <|
  CertTree.branch 9 15 (CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 17 false) .leaf) (CertTree.branch 13 15 (CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 17 false) .leaf) (CertTree.branch 4 15 (CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,24,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,25,false)]) <|
  CertTree.step (.killDeg 15 9 52 false) .leaf) (CertTree.branch 2 15 (CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,24,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,25,false)]) <|
  CertTree.step (.killDeg 15 9 52 false) .leaf) (CertTree.branch 2 3 (CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,122,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 3 9 10 false) .leaf) (CertTree.branch 3 15 (CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.killDeg 3 9 10 false) .leaf) (CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.branch 2 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 3 9 30 false) .leaf) (CertTree.branch 5 11 (CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,2,38,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,38,false)]) <|
  CertTree.step (.killDeg 12 9 118 false) .leaf) (CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.branch 5 8 (CertTree.branch 4 11 (CertTree.branch 3 16 (CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 3 9 2 false) .leaf) (CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.branch 4 14 (CertTree.branch 4 5 (CertTree.branch 2 13 (CertTree.branch 2 9 (CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.branch 4 12 (CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,124,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 2 [(9,9,false,1,116,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,124,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 2 [(9,9,false,2,124,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,4,false)]) <|
  CertTree.step (.killDeg 4 9 80 false) .leaf) (CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,2,120,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,2,120,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.branch 2 5 (CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,124,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,84,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 5 9 36 false) .leaf) (CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,2,116,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 17 512 512 2 [(9,9,false,1,36,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,72,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,88,false)]) <|
  CertTree.step (.killDeg 12 9 64 false) .leaf))) (CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,124,false)]) <|
  CertTree.step (.killDeg 12 9 118 false) .leaf)) (CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,124,false)]) <|
  CertTree.step (.killDeg 12 9 118 false) .leaf)) (CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,124,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,38,false)]) <|
  CertTree.step (.killDeg 12 9 116 false) .leaf)) (CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,36,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 12 9 116 false) .leaf))) (CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 4 9 89 false) .leaf)) (CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,118,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,70,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 5 9 38 false) .leaf)))))))))),
  ((21131,38213), CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,127,false)]) <|
  CertTree.step (.killDeg 10 9 89 false) .leaf),
  ((21131,41669), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21131,41676), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((21131,41795), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,1,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21131,41797), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,1,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21131,41801), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21131,41804), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((21131,42179), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21131,42181), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21131,42307), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,122,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,1,70,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.branch 3 15 (CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.killDeg 3 9 10 false) .leaf) (CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.killDeg 4 9 116 false) .leaf)),
  ((21131,42309), CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,127,false)]) <|
  CertTree.step (.killDeg 10 9 89 false) .leaf),
  ((21131,45127), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((21131,45133), CertTree.step (.killDeg 3 9 83 false) .leaf),
  ((21131,45139), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21131,45141), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,127,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21131,45145), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21131,45148), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((21131,45319), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21131,45325), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21131,263877), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21131,264003), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 10 9 27 false) .leaf),
  ((21131,264005), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 10 9 27 false) .leaf),
  ((21131,266837), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 21 false) .leaf),
  ((21131,266844), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21131,267335), CertTree.step (.killDeg 10 9 91 false) .leaf),
  ((21131,267347), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((21131,267349), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((21131,267527), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((21131,270919), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((21131,270925), CertTree.step (.killDeg 3 9 83 false) .leaf),
  ((21131,270931), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 21 false) .leaf),
  ((21131,270933), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 21 false) .leaf),
  ((21131,270937), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21131,270940), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((21131,271111), CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 85 false) .leaf),
  ((21131,271117), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21131,271431), CertTree.step (.killDeg 10 9 91 false) .leaf),
  ((21131,271443), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((21131,271445), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((21131,271495), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21131,271623), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((21131,274455), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 21 false) .leaf),
  ((21131,274461), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21131,528711), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 5 9 21 false) .leaf),
  ((21131,528717), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21131,532679), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21131,532685), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((21131,532807), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 5 9 21 false) .leaf),
  ((21131,532811), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21131,532813), CertTree.step (.killDeg 3 9 99 false) .leaf)]
theorem done21131 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data21131.map Prod.fst) :=
  solved_of_valid (trees := data21131) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
