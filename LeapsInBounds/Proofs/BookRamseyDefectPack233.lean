module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data19107 : Trees := [
  ((19107,18276), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.killDeg 7 9 23 false) .leaf),
  ((19107,21857), CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,2,113,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,2,88,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,50,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,91,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 3 9 81 false) .leaf),
  ((19107,25196), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.killDeg 7 9 23 false) .leaf),
  ((19107,25413), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,2,113,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,7,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 2 [(9,9,false,1,7,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.branch 0 3 (CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.killDeg 0 9 28 false) .leaf) (CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,0,63,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,20,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,61,false)]) <|
  CertTree.step (.killDeg 11 9 0 true) .leaf)),
  ((19107,25701), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((19107,25705), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((19107,25708), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((19107,25797), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((19107,25893), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,2,113,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,7,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 2 [(9,9,false,1,7,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.branch 0 3 (CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.killDeg 0 9 28 false) .leaf) (CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,112,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,92,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,0,63,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,0,70,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.killDeg 17 9 24 false) .leaf)),
  ((19107,25923), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((19107,25925), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((19107,28777), CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 12 9 29 false) .leaf),
  ((19107,28995), CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 12 9 29 false) .leaf),
  ((19107,34532), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((19107,34657), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,19,false)]) <|
  CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19107,34660), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,127,false)]) <|
  CertTree.step (.killDeg 7 9 21 false) .leaf),
  ((19107,36193), CertTree.step (.killDeg 11 9 1 false) .leaf),
  ((19107,37729), CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,3,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 2 [(9,9,false,1,3,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,1,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.branch 0 2 (CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 72 false) .leaf) (CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 4 false) .leaf)),
  ((19107,38113), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((19107,38241), CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,55,false)]) <|
  CertTree.step (.killDeg 7 9 75 false) .leaf),
  ((19107,41573), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,82,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,26,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,7,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 2 [(9,9,false,1,7,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.branch 0 11 (CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.branch 10 12 (CertTree.step (.pairStep 12 14 512 512 2 [(9,9,false,1,66,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,1,66,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 2 9 66 false) .leaf) (CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,2,50,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,2,0,true)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,2,0,true)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.branch 2 3 (CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 9 9 34 false) .leaf) (CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 1 9 52 false) .leaf))) (CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 11 9 98 false) .leaf)),
  ((19107,41577), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((19107,41580), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.killDeg 7 9 23 false) .leaf),
  ((19107,41669), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((19107,41765), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,7,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 2 [(9,9,false,1,7,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.branch 2 7 (CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 2 9 24 false) .leaf) (CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.branch 6 13 (CertTree.branch 0 3 (CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,20,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 11 9 2 false) .leaf) (CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,0,63,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,0,70,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.branch 3 16 (CertTree.branch 14 15 (CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 13 9 88 false) .leaf) (CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.branch 6 15 (CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 32 false) .leaf) (CertTree.branch 3 10 (CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,37,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,96,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,4,false)]) <|
  CertTree.step (.killDeg 4 9 20 false) .leaf) (CertTree.branch 9 13 (CertTree.branch 10 13 (CertTree.branch 10 15 (CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 32 false) .leaf) (CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 11 13 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,104,false)]) <|
  CertTree.branch 1 3 (CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,2,81,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,52,false)]) <|
  CertTree.step (.killDeg 7 9 0 true) .leaf) (CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,2,21,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,32,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,2,81,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.killDeg 8 9 0 true) .leaf))) (CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 32 false) .leaf)) (CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 32 false) .leaf))))) (CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 4 false) .leaf))) (CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.killDeg 7 9 0 true) .leaf))),
  ((19107,41795), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((19107,41797), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,7,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 2 [(9,9,false,1,7,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.branch 0 3 (CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,20,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 11 9 2 false) .leaf) (CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,0,63,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,20,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,106,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,92,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 11 9 0 true) .leaf)),
  ((19107,42083), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((19107,42085), CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 43 false) .leaf),
  ((19107,42089), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((19107,42092), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.killDeg 7 9 23 false) .leaf),
  ((19107,42149), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((19107,42179), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((19107,42181), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((19107,42275), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((19107,42277), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,122,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,123,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,3,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 2 [(9,9,false,1,3,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,1,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,36,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.branch 0 3 (CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 0 true) .leaf) (CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,0,7,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,116,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,92,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,110,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 1 9 39 false) .leaf)),
  ((19107,42307), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.killDeg 11 9 27 false) .leaf),
  ((19107,42309), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.killDeg 15 9 47 false) .leaf),
  ((19107,43113), CertTree.step (.killDeg 11 9 1 false) .leaf),
  ((19107,43331), CertTree.step (.killDeg 11 9 1 false) .leaf),
  ((19107,45155), CertTree.step (.killDeg 12 9 91 false) .leaf),
  ((19107,45161), CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 12 9 29 false) .leaf),
  ((19107,45251), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((19107,45347), CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 12 9 29 false) .leaf),
  ((19107,45379), CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 12 9 29 false) .leaf),
  ((19107,524909), CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,55,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.killDeg 4 9 88 false) .leaf),
  ((19107,525127), CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,85,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.killDeg 8 9 85 false) .leaf),
  ((19107,525415), CertTree.step (.killDeg 2 9 90 false) .leaf),
  ((19107,525419), CertTree.step (.killDeg 4 9 85 false) .leaf),
  ((19107,525421), CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,55,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.killDeg 4 9 88 false) .leaf),
  ((19107,525511), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((19107,525607), CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,85,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 2 [(9,9,false,1,85,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,57,false)]) <|
  CertTree.step (.killDeg 11 9 57 false) .leaf),
  ((19107,525639), CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.killDeg 3 9 85 false) .leaf),
  ((19107,528491), CertTree.step (.killDeg 4 9 91 false) .leaf),
  ((19107,532527), CertTree.step (.killDeg 4 9 92 false) .leaf),
  ((19107,532559), CertTree.step (.killDeg 4 9 92 false) .leaf)]
theorem done19107 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data19107.map Prod.fst) :=
  solved_of_valid (trees := data19107) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
