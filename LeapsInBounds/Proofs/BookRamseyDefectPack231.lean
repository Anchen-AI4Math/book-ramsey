module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data19049 : Trees := [
  ((19049,21730), CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,2,117,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,2,117,false)]) <|
  CertTree.step (.killDeg 12 9 27 false) .leaf),
  ((19049,25254), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,1,56,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.branch 3 13 (CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,92,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,2,92,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 19 false) .leaf) (CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,77,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,1,77,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,1,28,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.killDeg 14 9 0 true) .leaf)),
  ((19049,25702), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((19049,25763), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((19049,25765), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,115,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.branch 3 10 (CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,37,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.killDeg 14 9 0 true) .leaf) (CertTree.branch 2 13 (CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.branch 8 11 (CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.branch 1 3 (CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 8 512 512 2 [(9,9,false,1,56,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 9 9 21 false) .leaf) (CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,25,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,25,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 0 9 114 false) .leaf)) (CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 8 9 56 false) .leaf)) (CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,28,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.killDeg 4 9 20 false) .leaf))),
  ((19049,25766), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((19049,28835), CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 12 9 29 false) .leaf),
  ((19049,34530), CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,19,false)]) <|
  CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19049,34532), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.branch 8 15 (CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 32 false) .leaf) (CertTree.branch 13 15 (CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 32 false) .leaf) (CertTree.branch 8 16 (CertTree.branch 1 7 (CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,40,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,0,70,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,0,70,false)]) <|
  CertTree.step (.killDeg 7 9 24 false) .leaf) (CertTree.branch 3 4 (CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,1,77,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,77,false)]) <|
  CertTree.branch 2 4 (CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,62,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,77,false)]) <|
  CertTree.step (.killDeg 12 9 54 false) .leaf) (CertTree.step (.pairStep 0 2 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 2 false) .leaf)) (CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,1,81,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 16 false) .leaf))) (CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,46,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,1,77,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,40,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,0,45,false)]) <|
  CertTree.step (.killDeg 11 9 8 false) .leaf)))),
  ((19049,36066), CertTree.step (.killDeg 11 9 1 false) .leaf),
  ((19049,37602), CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 2 9 20 false) .leaf),
  ((19049,38113), CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,1,122,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 2 9 46 false) .leaf),
  ((19049,38114), CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,2,117,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,2,117,false)]) <|
  CertTree.step (.killDeg 12 9 27 false) .leaf),
  ((19049,41574), CertTree.step (.pairStep 0 2 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,82,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.branch 1 4 (CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,29,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,1,40,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 9 9 34 false) .leaf) (CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,72,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,5,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 34 false) .leaf)),
  ((19049,41635), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((19049,41637), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,0,119,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,0,22,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.branch 10 13 (CertTree.branch 10 15 (CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 52 false) .leaf) (CertTree.branch 7 11 (CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.branch 3 15 (CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 5 false) .leaf) (CertTree.branch 1 9 (CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 2 [(9,9,false,1,54,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,2,43,false)]) <|
  CertTree.step (.killDeg 3 9 43 false) .leaf) (CertTree.branch 1 4 (CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,2,29,false)]) <|
  CertTree.step (.killDeg 11 9 0 true) .leaf) (CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,61,false)]) <|
  CertTree.step (.killDeg 11 9 0 true) .leaf)))) (CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,33,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 11 9 66 false) .leaf))) (CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,1,54,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 11 9 2 false) .leaf)),
  ((19049,41638), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,1,56,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,0,119,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.branch 3 4 (CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 2 [(9,9,false,1,64,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,1,64,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,1,64,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,1,28,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,40,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 2 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 5 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,43,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,25,false)]) <|
  CertTree.step (.killDeg 12 9 4 false) .leaf) (CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 3 9 80 false) .leaf)),
  ((19049,42083), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((19049,42085), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,82,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,1,32,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 2 [(9,9,false,2,66,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.branch 1 14 (CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.killDeg 4 9 4 false) .leaf) (CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,1,47,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,2,74,false)]) <|
  CertTree.step (.killDeg 13 9 12 false) .leaf)),
  ((19049,42086), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,1,122,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,1,122,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 120 false) .leaf),
  ((19049,42090), CertTree.step (.killDeg 3 9 115 false) .leaf),
  ((19049,42092), CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,1,115,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,21,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,2,67,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,67,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,12,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,2,65,false)]) <|
  CertTree.step (.killDeg 9 9 35 false) .leaf),
  ((19049,42147), CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.killDeg 11 9 123 false) .leaf),
  ((19049,42149), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,122,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,0,119,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,123,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,44,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,96,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,54,false)]) <|
  CertTree.branch 2 3 (CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 5 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.killDeg 8 9 24 false) .leaf) (CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,92,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 9 9 28 false) .leaf)),
  ((19049,42150), CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 49 false) .leaf),
  ((19049,43171), CertTree.step (.killDeg 11 9 1 false) .leaf),
  ((19049,45155), CertTree.step (.killDeg 12 9 91 false) .leaf),
  ((19049,45162), CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 12 9 29 false) .leaf),
  ((19049,45219), CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 12 9 29 false) .leaf),
  ((19049,524967), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,88,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,28,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,85,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,85,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,2,92,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.killDeg 5 9 83 false) .leaf),
  ((19049,525415), CertTree.step (.killDeg 2 9 90 false) .leaf),
  ((19049,525422), CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,88,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.killDeg 4 9 29 false) .leaf),
  ((19049,525479), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,116,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((19049,532527), CertTree.step (.killDeg 4 9 92 false) .leaf)]
theorem done19049 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data19049.map Prod.fst) :=
  solved_of_valid (trees := data19049) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
