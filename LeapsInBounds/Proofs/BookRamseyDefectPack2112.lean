module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data267287 : Trees := [
  ((267287,21187), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,127,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,1,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((267287,21193), CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,59,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,103,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,57,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,50,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.killDeg 12 9 49 false) .leaf),
  ((267287,22723), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,95,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 3 9 122 false) .leaf),
  ((267287,25283), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((267287,25289), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,2,112,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,2,105,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,41,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,81,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,45,false)]) <|
  CertTree.step (.killDeg 12 9 42 false) .leaf),
  ((267287,25795), CertTree.step (.killDeg 10 9 1 false) .leaf),
  ((267287,26819), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 3 9 122 false) .leaf),
  ((267287,28747), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,1,43,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.killDeg 14 9 11 false) .leaf),
  ((267287,28761), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((267287,28811), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,53,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.branch 11 16 (CertTree.branch 8 14 (CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 14 9 8 false) .leaf) (CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.branch 6 8 (CertTree.branch 3 11 (CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 2 false) .leaf) (CertTree.branch 8 12 (CertTree.branch 6 9 (CertTree.branch 6 13 (CertTree.branch 2 6 (CertTree.branch 6 14 (CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 14 9 56 false) .leaf) (CertTree.branch 5 9 (CertTree.branch 9 14 (CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 14 9 4 false) .leaf) (CertTree.branch 9 16 (CertTree.branch 5 12 (CertTree.branch 4 13 (CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.killDeg 16 9 48 false) .leaf) (CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.branch 8 10 (CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,0,57,false)]) <|
  CertTree.step (.killDeg 10 9 32 false) .leaf) (CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.branch 3 16 (CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,72,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,2,84,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 13 9 52 false) .leaf) (CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 8 13 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.branch 0 6 (CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,122,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.killDeg 15 9 44 false) .leaf) (CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,122,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.killDeg 15 9 44 false) .leaf))))) (CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.killDeg 16 9 64 false) .leaf)) (CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,78,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,40,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.killDeg 11 9 80 false) .leaf))) (CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,78,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,40,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 80 false) .leaf))) (CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 14 9 56 false) .leaf)) (CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,40,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.killDeg 10 9 32 false) .leaf)) (CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 11 9 80 false) .leaf)) (CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,40,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,1,40,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,78,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,108,false)]) <|
  CertTree.step (.killDeg 12 9 44 false) .leaf))) (CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 14 9 56 false) .leaf))) (CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 16 false) .leaf)),
  ((267287,264899), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 11 9 27 false) .leaf),
  ((267287,270923), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((267287,270937), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((267287,270987), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,2,115,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,2,115,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.killDeg 16 9 23 false) .leaf),
  ((267287,528587), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,88,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 80 false) .leaf),
  ((267287,532679), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 5 9 21 false) .leaf),
  ((267287,532683), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,88,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 2 [(9,9,false,1,25,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 4 9 81 false) .leaf)]
theorem done267287 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data267287.map Prod.fst) :=
  solved_of_valid (trees := data267287) (by decide +kernel)

def data263815 : Trees := [
  ((263815,21193), CertTree.step (.killDeg 7 9 53 false) .leaf),
  ((263815,21315), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,21321), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,21827), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,22723), CertTree.step (.killDeg 7 9 53 false) .leaf),
  ((263815,22851), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,28743), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,28747), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,28755), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,28761), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,28811), CertTree.step (.killDeg 7 9 53 false) .leaf),
  ((263815,28935), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,28939), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,266841), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,268371), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,274459), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,528587), CertTree.step (.killDeg 7 9 53 false) .leaf),
  ((263815,528711), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((263815,528715), CertTree.step (.killDeg 7 9 55 false) .leaf)]
theorem done263815 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data263815.map Prod.fst) :=
  solved_of_valid (trees := data263815) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
