module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data26667 : Trees := [
  ((26667,18145), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((26667,18148), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((26667,21217), CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,113,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,29,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 6 9 89 false) .leaf),
  ((26667,25285), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,59,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,113,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,60,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.killDeg 13 9 10 false) .leaf),
  ((26667,34529), CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((26667,34532), CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,49,false)]) <|
  CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((26667,35553), CertTree.step (.killDeg 11 9 1 false) .leaf),
  ((26667,37601), CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,61,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,29,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 65 false) .leaf),
  ((26667,41573), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,2,34,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 5 false) .leaf),
  ((26667,41580), CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,21,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,2,60,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,106,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,106,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.branch 0 11 (CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 2 [(9,9,false,1,60,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,1,60,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.killDeg 5 9 10 false) .leaf) (CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,1,60,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 2 [(9,9,false,1,60,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.killDeg 5 9 10 false) .leaf)),
  ((26667,41637), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,60,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,2,60,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.branch 3 10 (CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 4 9 20 false) .leaf) (CertTree.branch 6 10 (CertTree.branch 3 4 (CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.killDeg 17 9 36 false) .leaf) (CertTree.step (.pairStep 0 3 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.branch 3 7 (CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.killDeg 8 9 24 false) .leaf) (CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 0 true) .leaf))) (CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,0,63,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.killDeg 13 9 48 false) .leaf))),
  ((26667,41667), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((26667,41669), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.killDeg 15 9 32 false) .leaf),
  ((26667,45251), CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 12 9 29 false) .leaf),
  ((26667,524903), CertTree.step (.killDeg 2 9 90 false) .leaf),
  ((26667,524909), CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.killDeg 4 9 88 false) .leaf),
  ((26667,524967), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,28,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,84,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,1,90,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,85,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,85,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.killDeg 12 9 81 false) .leaf),
  ((26667,524999), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,28,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,85,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,84,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,49,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 12 9 85 false) .leaf)]
theorem done26667 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data26667.map Prod.fst) :=
  solved_of_valid (trees := data26667) (by decide +kernel)

def data25223 : Trees := [
  ((25223,18273), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((25223,18276), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((25223,19297), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,2,113,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,1,81,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,2,60,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.killDeg 4 9 28 false) .leaf),
  ((25223,19681), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((25223,19809), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((25223,25705), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((25223,25708), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((25223,26729), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((25223,34529), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((25223,34532), CertTree.step (.killDeg 2 9 99 false) .leaf),
  ((25223,34657), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,1,81,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((25223,34660), CertTree.step (.killDeg 2 9 99 false) .leaf),
  ((25223,35553), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((25223,35681), CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,106,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,19,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.branch 12 15 (CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,2,0,true)]) <|
  CertTree.branch 8 13 (CertTree.branch 2 3 (CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.killDeg 9 9 20 false) .leaf) (CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.branch 1 2 (CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.killDeg 3 9 80 false) .leaf) (CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 12 9 20 false) .leaf))) (CertTree.step (.pairStep 8 16 512 512 2 [(9,9,false,1,44,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,46,false)]) <|
  CertTree.step (.killDeg 13 9 46 false) .leaf)) (CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 8 false) .leaf)),
  ((25223,36065), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((25223,36193), CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,127,false)]) <|
  CertTree.step (.killDeg 11 9 89 false) .leaf),
  ((25223,41577), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((25223,41580), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((25223,42083), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((25223,42085), CertTree.step (.killDeg 2 9 83 false) .leaf),
  ((25223,42089), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((25223,42092), CertTree.step (.killDeg 2 9 99 false) .leaf),
  ((25223,42275), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((25223,42277), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((25223,43107), CertTree.step (.killDeg 11 9 91 false) .leaf),
  ((25223,43113), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((25223,43299), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((25223,524907), CertTree.step (.killDeg 4 9 85 false) .leaf),
  ((25223,524909), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((25223,525415), CertTree.step (.killDeg 2 9 83 false) .leaf),
  ((25223,525419), CertTree.step (.killDeg 4 9 85 false) .leaf),
  ((25223,525421), CertTree.step (.killDeg 2 9 99 false) .leaf),
  ((25223,525607), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((25223,526443), CertTree.step (.killDeg 4 9 91 false) .leaf)]
theorem done25223 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data25223.map Prod.fst) :=
  solved_of_valid (trees := data25223) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
