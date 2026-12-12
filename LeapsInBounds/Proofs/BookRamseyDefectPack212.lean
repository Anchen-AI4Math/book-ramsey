module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data28699 : Trees := [
  ((28699,21189), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((28699,21196), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((28699,21701), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,71,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,25,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,2,24,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.branch 0 13 (CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,3,false)]) <|
  CertTree.step (.killDeg 0 9 19 false) .leaf) (CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.killDeg 13 9 16 false) .leaf)),
  ((28699,37571), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,127,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,19,false)]) <|
  CertTree.step (.killDeg 13 9 44 false) .leaf),
  ((28699,37573), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,2,55,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 15 9 55 false) .leaf),
  ((28699,37577), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((28699,37580), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((28699,38083), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,71,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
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
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.branch 13 15 (CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 17 false) .leaf) (CertTree.branch 2 15 (CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,24,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,25,false)]) <|
  CertTree.step (.killDeg 15 9 52 false) .leaf) (CertTree.branch 8 15 (CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 17 false) .leaf) (CertTree.branch 3 11 (CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.killDeg 11 9 22 false) .leaf) (CertTree.branch 3 15 (CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.killDeg 3 9 10 false) .leaf) (CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.branch 2 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 22 false) .leaf) (CertTree.branch 8 11 (CertTree.branch 5 12 (CertTree.branch 2 3 (CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 3 9 10 false) .leaf) (CertTree.branch 3 8 (CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.killDeg 12 9 80 false) .leaf) (CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,2,88,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 9 12 (CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 2 [(9,9,false,1,116,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.killDeg 13 9 44 false) .leaf) (CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.branch 0 2 (CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,1,55,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,127,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,1,59,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 13 9 16 false) .leaf) (CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,127,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,127,false)]) <|
  CertTree.step (.killDeg 12 9 16 false) .leaf))))) (CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,118,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 13 9 36 false) .leaf)) (CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 8 9 89 false) .leaf)))))))),
  ((28699,38085), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,106,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,126,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,71,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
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
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,84,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,57,false)]) <|
  CertTree.branch 3 15 (CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 4 9 80 false) .leaf) (CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,2,49,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 4 9 80 false) .leaf)),
  ((28699,263875), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 10 9 27 false) .leaf),
  ((28699,263877), CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 10 9 123 false) .leaf),
  ((28699,266823), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((28699,266829), CertTree.step (.killDeg 3 9 83 false) .leaf),
  ((28699,266837), CertTree.step (.killDeg 4 9 115 false) .leaf),
  ((28699,266844), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((28699,266887), CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 85 false) .leaf),
  ((28699,266893), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((28699,267335), CertTree.step (.killDeg 10 9 91 false) .leaf),
  ((28699,267349), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((28699,267399), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((28699,528583), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 5 9 21 false) .leaf),
  ((28699,528589), CertTree.step (.killDeg 3 9 113 false) .leaf)]
theorem done28699 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data28699.map Prod.fst) :=
  solved_of_valid (trees := data28699) (by decide +kernel)

def data21575 : Trees := [
  ((21575,25289), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,37577), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,41667), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,41673), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,43203), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,45145), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,45195), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,264899), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,266841), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,266891), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,270923), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,270931), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,270937), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,270983), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,270987), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,272467), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,272519), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,274459), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((21575,532683), CertTree.step (.killDeg 10 9 43 false) .leaf)]
theorem done21575 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data21575.map Prod.fst) :=
  solved_of_valid (trees := data21575) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
