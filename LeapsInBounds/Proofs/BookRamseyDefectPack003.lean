module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G00
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data264743 : Trees := [
  ((264743,49741), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((264743,49931), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((264743,50221), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((264743,50253), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((264743,50439), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((264743,50443), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((264743,53291), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((264743,53319), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((264743,53323), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((264743,82509), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,95,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,76,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,126,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,98,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,60,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 2 [(9,9,false,2,95,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,1,13,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,2,52,false)]) <|
  CertTree.branch 13 17 (CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 13 9 68 false) .leaf) (CertTree.branch 3 7 (CertTree.branch 5 7 (CertTree.branch 12 13 (CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,68,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,50,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,68,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,84,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,2,76,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,0,24,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,114,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,2,106,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 2 9 8 false) .leaf) (CertTree.branch 5 12 (CertTree.branch 1 14 (CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,82,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,72,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.killDeg 2 9 4 false) .leaf) (CertTree.branch 5 14 (CertTree.branch 2 14 (CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 8 false) .leaf) (CertTree.branch 9 14 (CertTree.branch 1 4 (CertTree.branch 4 9 (CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,76,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.killDeg 4 9 6 false) .leaf) (CertTree.branch 4 6 (CertTree.branch 12 14 (CertTree.branch 6 10 (CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,6,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,2,48,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.killDeg 3 9 90 false) .leaf) (CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,84,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,68,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 2 [(9,9,false,2,6,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,2,106,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,52,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,32,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 0 9 94 false) .leaf)) (CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,2,84,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 84 false) .leaf)) (CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,1,76,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,40,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,2,false)]) <|
  CertTree.step (.killDeg 7 9 8 false) .leaf))) (CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,50,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.killDeg 9 9 6 false) .leaf)) (CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 2 [(9,9,false,1,42,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,36,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.killDeg 17 9 64 false) .leaf))) (CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 8 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,52,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.killDeg 6 9 20 false) .leaf))) (CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,2,48,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 6 9 20 false) .leaf))) (CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,52,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,2,54,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,54,false)]) <|
  CertTree.step (.killDeg 8 9 80 false) .leaf)) (CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,1,52,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 2 [(9,9,false,2,32,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,1,40,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.killDeg 8 9 100 false) .leaf))),
  ((264743,82699), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((264743,82989), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,95,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,126,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,98,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,60,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,95,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,2,71,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,2,2,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.branch 13 17 (CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 13 9 72 false) .leaf) (CertTree.branch 6 8 (CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,2,122,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 6 9 122 false) .leaf) (CertTree.branch 2 13 (CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,8,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,122,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,2,82,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.killDeg 9 9 42 false) .leaf) (CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.branch 5 17 (CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,76,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,72,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,1,72,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,2,126,false)]) <|
  CertTree.step (.killDeg 7 9 10 false) .leaf) (CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.branch 0 1 (CertTree.branch 1 9 (CertTree.branch 1 13 (CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 13 9 18 false) .leaf) (CertTree.branch 5 9 (CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,102,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 6 9 72 false) .leaf) (CertTree.branch 2 10 (CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,84,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,122,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,94,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 2 [(9,9,false,2,42,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 6 9 42 false) .leaf) (CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.branch 10 17 (CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.killDeg 17 9 32 false) .leaf) (CertTree.branch 4 14 (CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,38,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,2,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 14 9 76 false) .leaf) (CertTree.branch 5 15 (CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,76,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,1,84,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.killDeg 15 9 50 false) .leaf) (CertTree.branch 7 9 (CertTree.branch 7 12 (CertTree.branch 0 9 (CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,1,94,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,1,94,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,76,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 2 [(9,9,false,2,94,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,10,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.killDeg 9 9 86 false) .leaf) (CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,42,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,122,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,2,116,false)]) <|
  CertTree.branch 0 6 (CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,1,94,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,76,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 7 9 68 false) .leaf) (CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,2,38,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,2,12,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,2,66,false)]) <|
  CertTree.step (.killDeg 3 9 40 false) .leaf))) (CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,2,116,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,1,84,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,1,84,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,2,116,false)]) <|
  CertTree.step (.killDeg 2 9 4 false) .leaf)) (CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,1,94,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,60,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.killDeg 9 9 70 false) .leaf)))))))) (CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,76,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,2,54,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,2,104,false)]) <|
  CertTree.step (.killDeg 15 9 50 false) .leaf)) (CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,76,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,2,54,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,2,104,false)]) <|
  CertTree.step (.killDeg 15 9 50 false) .leaf)))))),
  ((264743,83021), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((264743,83207), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((264743,83211), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((264743,86059), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,43,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,18,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,60,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,78,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,90,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,2,43,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,2,71,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,2,54,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 2 [(9,9,false,2,120,false)]) <|
  CertTree.branch 0 11 (CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,31,false)]) <|
  CertTree.step (.killDeg 11 9 0 true) .leaf) (CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,95,false)]) <|
  CertTree.step (.killDeg 16 9 0 true) .leaf)),
  ((264743,86087), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,2,76,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,60,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 2 [(9,9,false,2,90,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,43,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,1,13,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,2,43,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,2,71,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 2 [(9,9,false,2,54,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,12,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,2,120,false)]) <|
  CertTree.branch 0 11 (CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,63,false)]) <|
  CertTree.step (.killDeg 11 9 0 true) .leaf) (CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,31,false)]) <|
  CertTree.step (.killDeg 16 9 0 true) .leaf)),
  ((264743,86091), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((264743,148043), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((264743,148523), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((264743,148551), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((264743,148555), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((264743,197195), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((264743,197675), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((264743,197703), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((264743,197707), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((264743,540751), CertTree.step (.killDeg 11 9 127 false) .leaf),
  ((264743,589903), CertTree.step (.killDeg 16 9 92 false) .leaf)]
theorem done264743 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data264743.map Prod.fst) :=
  solved_of_valid (trees := data264743) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G00
