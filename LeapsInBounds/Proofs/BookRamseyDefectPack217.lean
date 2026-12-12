module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data21639 : Trees := [
  ((21639,21321), CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,2,113,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,47,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,71,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,57,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.killDeg 12 9 49 false) .leaf),
  ((21639,25289), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21639,25411), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((21639,25417), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((21639,26947), CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,47,false)]) <|
  CertTree.step (.killDeg 11 9 89 false) .leaf),
  ((21639,28761), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,2,46,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.branch 0 12 (CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,3,false)]) <|
  CertTree.step (.killDeg 10 9 0 true) .leaf) (CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,1,95,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,1,44,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,46,false)]) <|
  CertTree.step (.killDeg 12 9 38 false) .leaf)),
  ((21639,37577), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21639,37699), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21639,37705), CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.killDeg 7 9 127 false) .leaf),
  ((21639,39235), CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,47,false)]) <|
  CertTree.step (.killDeg 11 9 89 false) .leaf),
  ((21639,41667), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21639,41673), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21639,41795), CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,2,46,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.killDeg 12 9 46 false) .leaf),
  ((21639,41801), CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.killDeg 7 9 127 false) .leaf),
  ((21639,42307), CertTree.step (.killDeg 10 9 1 false) .leaf),
  ((21639,43203), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21639,43331), CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,47,false)]) <|
  CertTree.step (.killDeg 11 9 89 false) .leaf),
  ((21639,45131), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,2,46,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,82,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,110,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.branch 2 16 (CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,74,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,38,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,0,4,false)]) <|
  CertTree.step (.killDeg 8 9 36 false) .leaf) (CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,2,74,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 16 9 42 false) .leaf)),
  ((21639,45139), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,47,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21639,45145), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,59,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,37,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,108,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 2 [(9,9,false,1,45,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,108,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,2,106,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,2,108,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,1,100,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,72,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,1,108,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,2,72,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.killDeg 2 9 108 false) .leaf),
  ((21639,45323), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,2,46,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,110,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.branch 3 9 (CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,1,44,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 16 false) .leaf) (CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 0 true) .leaf)),
  ((21639,264003), CertTree.step (.killDeg 10 9 1 false) .leaf),
  ((21639,264899), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21639,265027), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 11 9 27 false) .leaf),
  ((21639,266827), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,82,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,47,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,46,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,123,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,84,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 81 false) .leaf),
  ((21639,266835), CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,46,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.killDeg 10 9 123 false) .leaf),
  ((21639,266841), CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,117,false)]) <|
  CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21639,267019), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,0,84,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,46,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 42 false) .leaf),
  ((21639,268371), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 11 9 21 false) .leaf),
  ((21639,270919), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((21639,270923), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,123,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,123,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,2,46,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,98,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,98,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 16 9 43 false) .leaf),
  ((21639,270931), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.killDeg 4 9 81 false) .leaf),
  ((21639,270937), CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,117,false)]) <|
  CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21639,270987), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21639,271111), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,2,27,false)]) <|
  CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21639,271115), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,2,46,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,1,87,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,22,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.branch 3 12 (CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 16 false) .leaf) (CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,36,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,2,120,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.killDeg 4 9 80 false) .leaf)),
  ((21639,271443), CertTree.step (.killDeg 10 9 1 false) .leaf),
  ((21639,272455), CertTree.step (.killDeg 11 9 91 false) .leaf),
  ((21639,272467), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 11 9 21 false) .leaf),
  ((21639,272647), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 21 false) .leaf),
  ((21639,274459), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,59,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,92,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,46,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,2,46,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 123 false) .leaf),
  ((21639,528715), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,88,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,71,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,37,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,88,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,7,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,2,110,false)]) <|
  CertTree.step (.killDeg 6 9 46 false) .leaf),
  ((21639,532683), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((21639,532807), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 5 9 21 false) .leaf),
  ((21639,532811), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,47,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 88 false) .leaf)]
theorem done21639 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data21639.map Prod.fst) :=
  solved_of_valid (trees := data21639) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
