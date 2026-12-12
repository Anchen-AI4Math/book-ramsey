module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data18115 : Trees := [
  ((18115,21324), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.killDeg 7 9 63 false) .leaf),
  ((18115,22853), CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,59,false)]) <|
  CertTree.step (.killDeg 11 9 89 false) .leaf),
  ((18115,28749), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((18115,28757), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((18115,28761), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,25,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,25,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,62,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.branch 4 8 (CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,2,112,false)]) <|
  CertTree.step (.killDeg 4 9 24 false) .leaf) (CertTree.branch 3 8 (CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.killDeg 3 9 24 false) .leaf) (CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.branch 2 6 (CertTree.step (.pairStep 6 8 512 512 2 [(9,9,false,1,49,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,1,58,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,1,115,false)]) <|
  CertTree.step (.killDeg 4 9 8 false) .leaf) (CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,1,112,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,60,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 1 9 81 false) .leaf)))),
  ((18115,28764), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((18115,28813), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18115,28935), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((18115,28939), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,2,113,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,59,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,57,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((18115,28941), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((18115,37580), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18115,37701), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((18115,37705), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,25,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,25,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,0,70,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,62,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.branch 1 8 (CertTree.step (.pairStep 0 8 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.killDeg 10 9 4 false) .leaf) (CertTree.branch 3 13 (CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 80 false) .leaf) (CertTree.branch 2 11 (CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 4 false) .leaf) (CertTree.branch 1 17 (CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,22,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.killDeg 17 9 20 false) .leaf) (CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.branch 3 5 (CertTree.branch 11 12 (CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.branch 3 6 (CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 4 false) .leaf) (CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.branch 0 4 (CertTree.step (.pairStep 0 2 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,0,54,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 8 9 16 false) .leaf) (CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,81,false)]) <|
  CertTree.step (.killDeg 4 9 60 false) .leaf))) (CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 2 [(9,9,false,1,32,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,2,38,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.killDeg 9 9 34 false) .leaf)) (CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 11 9 52 false) .leaf)))))),
  ((18115,37708), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.killDeg 7 9 63 false) .leaf),
  ((18115,38213), CertTree.step (.killDeg 10 9 1 false) .leaf),
  ((18115,39109), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18115,39235), CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,59,false)]) <|
  CertTree.step (.killDeg 11 9 89 false) .leaf),
  ((18115,39237), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,2,124,false)]) <|
  CertTree.step (.killDeg 11 9 26 false) .leaf),
  ((18115,45127), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((18115,45131), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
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
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,57,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.branch 0 10 (CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,2,24,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,2,38,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,1,38,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,38,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,24,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,24,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 2 [(9,9,false,1,74,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,2,74,false)]) <|
  CertTree.step (.killDeg 13 9 74 false) .leaf) (CertTree.step (.pairStep 0 2 512 512 2 [(9,9,false,1,63,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,2,24,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,1,38,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.killDeg 6 9 34 false) .leaf)),
  ((18115,45133), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,1,114,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.killDeg 7 9 62 false) .leaf),
  ((18115,45139), CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.killDeg 10 9 123 false) .leaf),
  ((18115,45141), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,81,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,1,81,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,83,false)]) <|
  CertTree.step (.killDeg 4 9 41 false) .leaf),
  ((18115,45145), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,122,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,25,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,25,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,2,96,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,2,60,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,62,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,2,60,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,1,120,false)]) <|
  CertTree.branch 0 1 (CertTree.step (.pairStep 0 2 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,19,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.killDeg 17 9 29 false) .leaf) (CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,19,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.killDeg 17 9 29 false) .leaf)),
  ((18115,45148), CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.killDeg 3 9 119 false) .leaf),
  ((18115,45191), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18115,45195), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18115,45197), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18115,45319), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((18115,45323), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,59,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,2,61,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,123,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,61,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.killDeg 4 9 81 false) .leaf),
  ((18115,45325), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,2,112,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.killDeg 3 9 86 false) .leaf),
  ((18115,265029), CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.killDeg 7 9 51 false) .leaf),
  ((18115,266829), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,82,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,59,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,84,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,123,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 81 false) .leaf),
  ((18115,266837), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,2,27,false)]) <|
  CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((18115,266841), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,0,84,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,25,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,25,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.branch 2 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 4 false) .leaf) (CertTree.branch 3 12 (CertTree.branch 0 11 (CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.killDeg 10 9 64 false) .leaf) (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.branch 3 13 (CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 10 9 0 true) .leaf) (CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 0 16 (CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,59,false)]) <|
  CertTree.step (.killDeg 10 9 0 true) .leaf) (CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,116,false)]) <|
  CertTree.branch 1 6 (CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,0,26,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,32,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,38,false)]) <|
  CertTree.step (.killDeg 5 9 114 false) .leaf) (CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 2 [(9,9,false,1,84,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.killDeg 16 9 16 false) .leaf))))) (CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.killDeg 10 9 32 false) .leaf))),
  ((18115,266844), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.killDeg 7 9 63 false) .leaf),
  ((18115,266893), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18115,267015), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,2,27,false)]) <|
  CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((18115,267019), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,57,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 2 [(9,9,false,1,32,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.branch 3 12 (CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.branch 4 12 (CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.branch 2 12 (CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,60,false)]) <|
  CertTree.step (.killDeg 12 9 80 false) .leaf) (CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.branch 5 11 (CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,1,38,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,38,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,24,false)]) <|
  CertTree.step (.killDeg 5 9 114 false) .leaf) (CertTree.branch 4 13 (CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,0,92,false)]) <|
  CertTree.step (.killDeg 16 9 80 false) .leaf) (CertTree.branch 4 9 (CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,2,112,false)]) <|
  CertTree.step (.killDeg 9 9 20 false) .leaf) (CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.branch 2 6 (CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.branch 8 11 (CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,2,84,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,2,84,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.killDeg 16 9 80 false) .leaf) (CertTree.branch 1 2 (CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,59,false)]) <|
  CertTree.step (.killDeg 10 9 4 false) .leaf) (CertTree.branch 0 2 (CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,59,false)]) <|
  CertTree.step (.killDeg 10 9 4 false) .leaf) (CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,2,60,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.killDeg 16 9 80 false) .leaf)))) (CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,2,60,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.killDeg 16 9 80 false) .leaf)))))) (CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.killDeg 10 9 32 false) .leaf)) (CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 10 9 32 false) .leaf)),
  ((18115,267021), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,30,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,59,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 16 9 58 false) .leaf),
  ((18115,267349), CertTree.step (.killDeg 10 9 1 false) .leaf),
  ((18115,267527), CertTree.step (.killDeg 10 9 1 false) .leaf),
  ((18115,268359), CertTree.step (.killDeg 11 9 91 false) .leaf),
  ((18115,268371), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 11 9 21 false) .leaf),
  ((18115,268373), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 11 9 21 false) .leaf),
  ((18115,268423), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18115,268551), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 21 false) .leaf),
  ((18115,274447), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((18115,274455), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((18115,274459), CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,59,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.killDeg 10 9 123 false) .leaf),
  ((18115,274461), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,2,112,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,1,62,false)]) <|
  CertTree.step (.killDeg 3 9 24 false) .leaf),
  ((18115,528589), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18115,528711), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 5 9 21 false) .leaf),
  ((18115,528715), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((18115,528717), CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.killDeg 7 9 83 false) .leaf)]
theorem done18115 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data18115.map Prod.fst) :=
  solved_of_valid (trees := data18115) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
