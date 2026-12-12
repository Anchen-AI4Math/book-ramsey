module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data263763 : Trees := [
  ((263763,21189), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((263763,21193), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.branch 3 13 (CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 80 false) .leaf) (CertTree.branch 3 11 (CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 4 false) .leaf) (CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 4 11 (CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.branch 4 13 (CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 14 9 28 false) .leaf) (CertTree.branch 4 7 (CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,93,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,60,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,0,95,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.branch 8 10 (CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.killDeg 10 9 40 false) .leaf) (CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.branch 2 8 (CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,57,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.killDeg 17 9 21 false) .leaf) (CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.killDeg 8 9 23 false) .leaf))) (CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,92,false)]) <|
  CertTree.step (.killDeg 12 9 16 false) .leaf))) (CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 16 false) .leaf)))),
  ((263763,21196), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,56,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.branch 0 2 (CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,91,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.killDeg 10 9 4 false) .leaf) (CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,2,91,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.killDeg 10 9 4 false) .leaf)),
  ((263763,21701), CertTree.step (.killDeg 10 9 1 false) .leaf),
  ((263763,22723), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,95,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 3 9 90 false) .leaf),
  ((263763,22725), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.killDeg 11 9 27 false) .leaf),
  ((263763,28743), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((263763,28747), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,82,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,120,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.branch 0 2 (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,63,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,1,63,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.killDeg 6 9 50 false) .leaf) (CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.killDeg 1 9 10 false) .leaf)),
  ((263763,28749), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 14 9 11 false) .leaf),
  ((263763,28757), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((263763,28761), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((263763,28764), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((263763,28807), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((263763,28811), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,123,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,121,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,121,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,2,52,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.killDeg 8 9 80 false) .leaf),
  ((263763,28813), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,122,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,122,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,2,78,false)]) <|
  CertTree.step (.killDeg 7 9 48 false) .leaf),
  ((263763,266893), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.killDeg 0 9 52 false) .leaf),
  ((263763,268423), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 21 false) .leaf),
  ((263763,274447), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((263763,274461), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((263763,528583), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 5 9 21 false) .leaf),
  ((263763,528587), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((263763,528589), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 2 [(9,9,false,1,17,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,17,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.step (.killDeg 10 9 35 false) .leaf)]
theorem done263763 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data263763.map Prod.fst) :=
  solved_of_valid (trees := data263763) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
