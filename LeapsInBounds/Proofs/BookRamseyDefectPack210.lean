module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data21063 : Trees := [
  ((21063,41673), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,0,119,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,37,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,37,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.branch 3 12 (CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 3 9 17 false) .leaf) (CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,56,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,56,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,5,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,116,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 4 9 116 false) .leaf)),
  ((21063,42179), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,127,false)]) <|
  CertTree.step (.killDeg 10 9 26 false) .leaf),
  ((21063,45145), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,127,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,37,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,3,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 2 [(9,9,false,2,37,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,1,37,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,2,35,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,101,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.branch 0 7 (CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,1,33,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.killDeg 16 9 33 false) .leaf) (CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 2 [(9,9,false,1,33,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.killDeg 16 9 33 false) .leaf)),
  ((21063,45195), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,103,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,37,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,127,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,37,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.branch 4 12 (CertTree.step (.pairStep 8 12 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,1,46,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,36,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,61,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 2 [(9,9,false,1,44,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,2,76,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,14,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf) (CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.killDeg 14 9 49 false) .leaf)),
  ((21063,270937), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,0,84,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,37,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.branch 6 17 (CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,19,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,2,33,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,32,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,1,32,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,1,1,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,1,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.branch 3 10 (CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 2 [(9,9,false,2,50,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 2 [(9,9,false,2,50,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 11 9 50 false) .leaf) (CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,2,50,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 2 [(9,9,false,2,50,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 10 9 50 false) .leaf)) (CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 6 9 51 false) .leaf)),
  ((21063,270987), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,23,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,37,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.branch 0 2 (CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.killDeg 16 9 21 false) .leaf) (CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,2,76,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,2,21,false)]) <|
  CertTree.step (.killDeg 6 9 42 false) .leaf)),
  ((21063,271443), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((21063,271495), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((21063,274459), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,24,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,92,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,2,50,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,2,35,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,2,66,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.killDeg 9 9 68 false) .leaf),
  ((21063,532683), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,88,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 2 [(9,9,false,1,25,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.killDeg 14 9 49 false) .leaf)]
theorem done21063 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data21063.map Prod.fst) :=
  solved_of_valid (trees := data21063) (by decide +kernel)

def data21075 : Trees := [
  ((21075,25292), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((21075,25797), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((21075,28813), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((21075,37580), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,38085), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,41669), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,41673), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,41676), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,42179), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,42181), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,45133), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,127,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21075,45148), CertTree.step (.killDeg 4 9 51 false) .leaf),
  ((21075,45191), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,45195), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,45197), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 2 [(9,9,false,1,118,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 3 9 118 false) .leaf),
  ((21075,263877), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,266893), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,267399), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,270925), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,115,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21075,270940), CertTree.step (.killDeg 4 9 51 false) .leaf),
  ((21075,270983), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,270987), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,270989), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,271431), CertTree.step (.killDeg 10 9 91 false) .leaf),
  ((21075,271445), CertTree.step (.killDeg 4 9 51 false) .leaf),
  ((21075,271495), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,274447), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21075,274461), CertTree.step (.killDeg 4 9 51 false) .leaf),
  ((21075,528589), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,532679), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,2,21,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,1,39,false)]) <|
  CertTree.step (.killDeg 4 9 49 false) .leaf),
  ((21075,532683), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((21075,532685), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,113,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf)]
theorem done21075 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data21075.map Prod.fst) :=
  solved_of_valid (trees := data21075) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
