module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data21587 : Trees := [
  ((21587,21196), CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((21587,25285), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((21587,25289), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,115,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 3 12 (CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 16 false) .leaf) (CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,56,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.branch 8 10 (CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.branch 1 7 (CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,5,false)]) <|
  CertTree.step (.killDeg 7 9 80 false) .leaf) (CertTree.branch 1 3 (CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 28 false) .leaf) (CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,2,81,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,92,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.killDeg 3 9 48 false) .leaf))) (CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 8 9 56 false) .leaf))),
  ((21587,25292), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((21587,26821), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 3 9 30 false) .leaf),
  ((21587,28813), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 3 11 (CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 13 9 81 false) .leaf) (CertTree.branch 9 11 (CertTree.branch 2 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf) (CertTree.branch 11 16 (CertTree.branch 2 13 (CertTree.branch 0 1 (CertTree.branch 2 8 (CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,49,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,2,112,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.killDeg 13 9 16 false) .leaf) (CertTree.branch 4 9 (CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 4 9 80 false) .leaf) (CertTree.branch 0 13 (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.killDeg 13 9 20 false) .leaf) (CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.branch 11 17 (CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 2 [(9,9,false,1,81,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,5,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 17 9 80 false) .leaf) (CertTree.branch 0 17 (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.killDeg 13 9 20 false) .leaf) (CertTree.branch 1 8 (CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,1,81,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 13 9 24 false) .leaf) (CertTree.branch 1 7 (CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,5,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,24,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,0,5,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,1,78,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 0 9 82 false) .leaf) (CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,4,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,20,false)]) <|
  CertTree.step (.killDeg 4 9 18 false) .leaf)))))))) (CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 13 9 84 false) .leaf)) (CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,62,false)]) <|
  CertTree.step (.killDeg 12 9 30 false) .leaf)) (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf))) (CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 13 9 81 false) .leaf))),
  ((21587,37573), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21587,37577), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,62,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 0 11 (CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.killDeg 11 9 54 false) .leaf) (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.branch 2 11 (CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,54,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,1,30,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 11 9 22 false) .leaf) (CertTree.branch 3 11 (CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 54 false) .leaf) (CertTree.branch 16 17 (CertTree.branch 3 5 (CertTree.branch 3 8 (CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 8 9 56 false) .leaf) (CertTree.branch 4 15 (CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 5 false) .leaf) (CertTree.branch 3 13 (CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 0 true) .leaf) (CertTree.branch 4 16 (CertTree.branch 1 6 (CertTree.branch 1 3 (CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 16 false) .leaf) (CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.branch 3 4 (CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 13 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 8 9 83 false) .leaf) (CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,40,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 2 [(9,9,false,1,40,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.killDeg 12 9 120 false) .leaf))) (CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,126,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,37,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,77,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,95,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 60 false) .leaf)) (CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,40,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 80 false) .leaf))))) (CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 22 false) .leaf)) (CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,40,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,77,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,4,false)]) <|
  CertTree.step (.killDeg 8 9 33 false) .leaf))))),
  ((21587,37580), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,127,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,59,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,101,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,103,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,71,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,57,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,95,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,1,93,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,45,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,93,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,93,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,100,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,100,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,36,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,27,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,4,false)]) <|
  CertTree.step (.killDeg 6 9 18 false) .leaf),
  ((21587,39109), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,2,126,false)]) <|
  CertTree.step (.killDeg 11 9 26 false) .leaf),
  ((21587,41667), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21587,41669), CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.killDeg 15 9 81 false) .leaf),
  ((21587,41673), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,122,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,0,119,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 8 10 (CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,0,57,false)]) <|
  CertTree.step (.killDeg 10 9 32 false) .leaf) (CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.branch 3 12 (CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 16 false) .leaf) (CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,62,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,56,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,54,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.branch 3 4 (CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 4 false) .leaf) (CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 4 false) .leaf)))),
  ((21587,41676), CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 49 false) .leaf),
  ((21587,42181), CertTree.step (.killDeg 10 9 1 false) .leaf),
  ((21587,43203), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,119,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.killDeg 3 9 62 false) .leaf),
  ((21587,43205), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,2,126,false)]) <|
  CertTree.step (.killDeg 11 9 26 false) .leaf),
  ((21587,45133), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,1,127,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,82,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.branch 2 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf) (CertTree.branch 0 17 (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.killDeg 17 9 20 false) .leaf) (CertTree.branch 4 12 (CertTree.branch 2 17 (CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,44,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 18 false) .leaf) (CertTree.branch 16 17 (CertTree.branch 4 15 (CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 5 false) .leaf) (CertTree.branch 14 16 (CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,74,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,74,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,74,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,2,74,false)]) <|
  CertTree.step (.killDeg 13 9 74 false) .leaf) (CertTree.branch 9 16 (CertTree.branch 0 13 (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 13 9 30 false) .leaf) (CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.branch 2 12 (CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,30,false)]) <|
  CertTree.step (.killDeg 12 9 30 false) .leaf) (CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.branch 0 2 (CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,2,18,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.killDeg 5 9 22 false) .leaf) (CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.killDeg 0 9 18 false) .leaf)))) (CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,0,4,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.killDeg 5 9 4 false) .leaf)))) (CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 105 false) .leaf))) (CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,44,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,1,36,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 34 false) .leaf)))),
  ((21587,45148), CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,108,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 2 11 (CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.killDeg 11 9 62 false) .leaf) (CertTree.branch 3 11 (CertTree.step (.pairStep 0 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf) (CertTree.branch 0 3 (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,1,30,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 11 9 30 false) .leaf) (CertTree.branch 1 3 (CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,1,30,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 30 false) .leaf) (CertTree.branch 9 11 (CertTree.branch 11 16 (CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.branch 3 5 (CertTree.branch 3 13 (CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,54,false)]) <|
  CertTree.branch 2 17 (CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,60,false)]) <|
  CertTree.step (.killDeg 12 9 44 false) .leaf) (CertTree.branch 2 5 (CertTree.branch 11 13 (CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.branch 2 12 (CertTree.branch 12 17 (CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,60,false)]) <|
  CertTree.step (.killDeg 12 9 44 false) .leaf) (CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,2,108,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,1,108,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,108,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,2,36,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,1,36,false)]) <|
  CertTree.branch 0 4 (CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,106,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.killDeg 13 9 4 false) .leaf) (CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf))) (CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 13 9 22 false) .leaf)) (CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.branch 2 6 (CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.killDeg 6 9 34 false) .leaf) (CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,54,false)]) <|
  CertTree.step (.killDeg 12 9 34 false) .leaf))) (CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,62,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,106,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,1,106,false)]) <|
  CertTree.step (.killDeg 4 9 2 false) .leaf))) (CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.branch 12 15 (CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.killDeg 15 9 0 true) .leaf) (CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.branch 6 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf) (CertTree.branch 14 16 (CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf) (CertTree.branch 5 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf) (CertTree.branch 6 16 (CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf) (CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.branch 0 16 (CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 9 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,116,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 13 9 2 false) .leaf) (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.killDeg 17 9 10 false) .leaf)))))))) (CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.branch 12 15 (CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,50,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 14 9 34 false) .leaf) (CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf))) (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf)) (CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,4,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,54,false)]) <|
  CertTree.step (.killDeg 12 9 54 false) .leaf)))))),
  ((21587,45191), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,47,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21587,45195), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 4 15 (CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 4 false) .leaf) (CertTree.branch 11 16 (CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.branch 1 2 (CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,63,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,62,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,62,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.killDeg 12 9 12 false) .leaf) (CertTree.branch 0 2 (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,63,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,62,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,62,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.killDeg 12 9 12 false) .leaf) (CertTree.branch 2 7 (CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,60,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,40,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 2 [(9,9,false,1,40,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,78,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 2 [(9,9,false,2,122,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 2 [(9,9,false,1,74,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,2,76,false)]) <|
  CertTree.step (.killDeg 14 9 49 false) .leaf) (CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 56 false) .leaf)))) (CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf))),
  ((21587,45197), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,119,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,118,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,40,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,84,false)]) <|
  CertTree.branch 0 10 (CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 4 9 80 false) .leaf) (CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,96,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 84 false) .leaf)),
  ((21587,263877), CertTree.step (.killDeg 10 9 1 false) .leaf),
  ((21587,264899), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 11 9 27 false) .leaf),
  ((21587,264901), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 11 9 27 false) .leaf),
  ((21587,266829), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,126,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,11,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,127,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,2,11,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,116,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 12 9 11 false) .leaf),
  ((21587,266844), CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,0,84,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.branch 2 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf) (CertTree.branch 3 13 (CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 16 false) .leaf) (CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 0 2 (CertTree.branch 1 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.branch 2 12 (CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.killDeg 14 9 79 false) .leaf) (CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 13 9 16 false) .leaf)) (CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 13 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 12 9 18 false) .leaf)) (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 12 9 18 false) .leaf)))),
  ((21587,266887), CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,123,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.killDeg 10 9 123 false) .leaf),
  ((21587,266891), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,0,84,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,2,84,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,68,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.branch 7 11 (CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,52,false)]) <|
  CertTree.step (.killDeg 7 9 84 false) .leaf) (CertTree.branch 6 13 (CertTree.branch 4 12 (CertTree.branch 1 17 (CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,108,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,108,false)]) <|
  CertTree.step (.killDeg 12 9 16 false) .leaf) (CertTree.branch 0 17 (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,108,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,108,false)]) <|
  CertTree.step (.killDeg 12 9 16 false) .leaf) (CertTree.branch 12 17 (CertTree.branch 12 15 (CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 8 9 44 false) .leaf) (CertTree.branch 5 8 (CertTree.branch 4 13 (CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,1,64,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,1,64,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,92,false)]) <|
  CertTree.step (.killDeg 5 9 42 false) .leaf) (CertTree.branch 11 17 (CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,2,112,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.killDeg 16 9 84 false) .leaf) (CertTree.branch 11 15 (CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,126,false)]) <|
  CertTree.branch 8 16 (CertTree.branch 7 13 (CertTree.branch 1 4 (CertTree.branch 0 4 (CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 16 9 8 false) .leaf) (CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,108,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 12 9 8 false) .leaf)) (CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,108,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 12 9 8 false) .leaf)) (CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,0,24,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.killDeg 16 9 32 false) .leaf)) (CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 8 9 84 false) .leaf)) (CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,4,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,2,114,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,1,64,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 2 [(9,9,false,1,100,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.killDeg 9 9 40 false) .leaf)))) (CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.killDeg 16 9 84 false) .leaf))) (CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 12 9 18 false) .leaf)))) (CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.killDeg 16 9 80 false) .leaf)) (CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.killDeg 16 9 80 false) .leaf))),
  ((21587,266893), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,43,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,59,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,59,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,59,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,109,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,109,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 81 false) .leaf),
  ((21587,268423), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 21 false) .leaf),
  ((21587,270919), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((21587,270923), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,1,82,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,2,34,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,2,66,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.branch 0 2 (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,123,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,114,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,1,78,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,2,20,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.killDeg 13 9 74 false) .leaf) (CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,123,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,59,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf)),
  ((21587,270925), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,1,112,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,1,87,false)]) <|
  CertTree.step (.killDeg 3 9 112 false) .leaf),
  ((21587,270933), CertTree.step (.killDeg 4 9 115 false) .leaf),
  ((21587,270937), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,2,115,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,0,84,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,21,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 3 12 (CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 16 false) .leaf) (CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 2 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf) (CertTree.branch 9 17 (CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,121,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 16 9 18 false) .leaf) (CertTree.branch 0 17 (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.killDeg 1 9 99 false) .leaf) (CertTree.branch 0 16 (CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,0,21,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,1,82,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,1,11,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,1,11,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,74,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,74,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,35,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,76,false)]) <|
  CertTree.step (.killDeg 11 9 76 false) .leaf) (CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,1,98,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,19,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,0,26,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,5,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.killDeg 11 9 12 false) .leaf)))))),
  ((21587,270940), CertTree.step (.killDeg 4 9 115 false) .leaf),
  ((21587,270983), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((21587,270987), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,22,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,123,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,2,84,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,1,64,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,2,48,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,1,64,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.branch 3 12 (CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 16 false) .leaf) (CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,84,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.branch 0 2 (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,123,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 8 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,1,122,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 112 false) .leaf) (CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,123,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.killDeg 16 9 0 true) .leaf))),
  ((21587,270989), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,2,112,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,112,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,99,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 7 9 84 false) .leaf),
  ((21587,271495), CertTree.step (.killDeg 10 9 1 false) .leaf),
  ((21587,272455), CertTree.step (.killDeg 11 9 91 false) .leaf),
  ((21587,272469), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 21 false) .leaf),
  ((21587,272519), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 21 false) .leaf),
  ((21587,274447), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21587,274461), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,2,115,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,24,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,92,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,92,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,36,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 2 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf) (CertTree.branch 2 13 (CertTree.branch 1 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,1,66,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,1,66,false)]) <|
  CertTree.branch 0 2 (CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,21,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,20,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.killDeg 12 9 2 false) .leaf) (CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,2,20,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,2,18,false)]) <|
  CertTree.step (.killDeg 1 9 2 false) .leaf)) (CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,1,66,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 16 9 10 false) .leaf)) (CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,52,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.killDeg 12 9 10 false) .leaf))),
  ((21587,528589), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,62,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,54,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 11 9 80 false) .leaf),
  ((21587,532679), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 5 9 21 false) .leaf),
  ((21587,532683), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((21587,532685), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,112,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,112,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 81 false) .leaf)]
theorem done21587 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data21587.map Prod.fst) :=
  solved_of_valid (trees := data21587) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
