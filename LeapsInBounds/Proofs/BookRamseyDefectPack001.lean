module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G00
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data19045 : Trees := [
  ((19045,49931), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((19045,50222), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((19045,50439), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((19045,50443), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((19045,53291), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((19045,82699), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((19045,82990), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,95,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,98,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,114,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,100,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,95,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,2,71,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,3,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 0 5 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,62,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.branch 13 14 (CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,2,82,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.killDeg 17 9 0 true) .leaf) (CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,116,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,2,114,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,1,46,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,12,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,40,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,1,114,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,114,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 1 [(9,9,true,1,114,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 17 9 0 true) .leaf)),
  ((19045,83207), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((19045,83211), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((19045,86059), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,50,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,23,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,100,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,74,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,11,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,2,23,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,2,23,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,3,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,74,false)]) <|
  CertTree.branch 13 17 (CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.killDeg 17 9 34 false) .leaf) (CertTree.branch 6 12 (CertTree.branch 3 12 (CertTree.branch 7 17 (CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,76,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 2 [(9,9,false,0,88,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,24,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.killDeg 3 9 88 false) .leaf) (CertTree.branch 2 7 (CertTree.branch 7 8 (CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,72,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 2 [(9,9,false,2,72,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,1,72,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,1,72,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,64,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,78,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,78,false)]) <|
  CertTree.step (.killDeg 12 9 56 false) .leaf) (CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.branch 6 8 (CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,1,72,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,90,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,64,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,76,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.killDeg 12 9 72 false) .leaf) (CertTree.branch 13 15 (CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 3 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.branch 0 17 (CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,6,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,6,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 2 [(9,9,false,2,6,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.killDeg 14 9 6 false) .leaf) (CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,74,false)]) <|
  CertTree.step (.killDeg 12 9 10 false) .leaf)) (CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,76,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 2 [(9,9,false,2,72,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 2 [(9,9,false,1,72,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,14,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,40,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,72,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,1,74,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.killDeg 8 9 40 false) .leaf)))) (CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,1,72,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,1,72,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,32,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.killDeg 6 9 60 false) .leaf))) (CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,74,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,2,74,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,1,74,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,1,78,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,78,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,78,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,1,40,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,78,false)]) <|
  CertTree.step (.killDeg 13 9 32 false) .leaf)) (CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,1,74,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,1,74,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,64,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 8 9 72 false) .leaf))),
  ((19045,98862), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,95,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,98,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,100,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,95,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,3,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,2,66,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 0 5 512 512 2 [(9,9,false,2,94,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.branch 9 17 (CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 13 9 0 true) .leaf) (CertTree.step (.pairStep 6 9 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,2,106,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,108,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,1,86,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,108,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 13 9 0 true) .leaf)),
  ((19045,99079), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((19045,99083), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((19045,99373), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((19045,99374), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((19045,99591), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((19045,99595), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((19045,102439), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,23,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,100,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,74,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,2,23,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,2,23,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,3,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,2,66,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.branch 4 5 (CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.branch 13 17 (CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.killDeg 17 9 48 false) .leaf) (CertTree.branch 3 8 (CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,2,124,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 3 9 124 false) .leaf) (CertTree.branch 0 1 (CertTree.branch 1 15 (CertTree.branch 1 17 (CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.killDeg 17 9 12 false) .leaf) (CertTree.branch 2 13 (CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,50,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,126,false)]) <|
  CertTree.step (.killDeg 12 9 20 false) .leaf) (CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,78,false)]) <|
  CertTree.branch 2 15 (CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,102,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 3 9 48 false) .leaf) (CertTree.branch 0 10 (CertTree.step (.pairStep 0 3 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,1,112,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,1,68,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,62,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,62,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 2 [(9,9,false,1,76,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.killDeg 12 9 12 false) .leaf) (CertTree.branch 10 14 (CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,50,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,50,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.branch 0 4 (CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,86,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 2 [(9,9,false,2,84,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,78,false)]) <|
  CertTree.step (.killDeg 15 9 82 false) .leaf) (CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,0,true)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 6 13 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,78,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,74,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.killDeg 9 9 54 false) .leaf)) (CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 18 false) .leaf)))))) (CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,84,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,106,false)]) <|
  CertTree.step (.killDeg 12 9 20 false) .leaf)) (CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,62,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,84,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,106,false)]) <|
  CertTree.step (.killDeg 12 9 20 false) .leaf)))) (CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 17 9 0 true) .leaf)),
  ((19045,102443), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((19045,148523), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((19045,164395), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((19045,164903), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((19045,164907), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((19045,197163), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((19045,197671), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((19045,197675), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((19045,279567), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((19045,295439), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((19045,295951), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((19045,328207), CertTree.step (.killDeg 16 9 85 false) .leaf),
  ((19045,328719), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((19045,557103), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((19045,589871), CertTree.step (.killDeg 16 9 92 false) .leaf)]
theorem done19045 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data19045.map Prod.fst) :=
  solved_of_valid (trees := data19045) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G00
