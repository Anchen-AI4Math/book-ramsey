module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G20
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data266837 : Trees := [
  ((266837,22114), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,116,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.killDeg 10 9 83 false) .leaf),
  ((266837,26179), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((266837,26194), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((266837,26209), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,0,63,false)]) <|
  CertTree.step (.killDeg 2 9 19 false) .leaf),
  ((266837,26210), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,74,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,94,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,113,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((266837,29195), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((266837,29210), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((266837,29219), CertTree.step (.killDeg 5 9 83 false) .leaf),
  ((266837,29222), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((266837,29225), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,0,52,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.killDeg 12 9 21 false) .leaf),
  ((266837,29226), CertTree.step (.pairStep 0 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,95,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 13 512 512 2 [(9,9,false,2,23,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,124,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.killDeg 12 9 23 false) .leaf),
  ((266837,29715), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((266837,29731), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,115,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 12 9 21 false) .leaf),
  ((266837,271907), CertTree.step (.killDeg 17 9 51 false) .leaf),
  ((266837,529002), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,0,83,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,1,124,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,124,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 5 9 19 false) .leaf),
  ((266837,529507), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 12 9 83 false) .leaf),
  ((266837,533067), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((266837,533082), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((266837,533091), CertTree.step (.killDeg 5 9 83 false) .leaf),
  ((266837,533094), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((266837,533097), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,90,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,2,50,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 4 9 19 false) .leaf),
  ((266837,533098), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,2,117,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 1 [(9,9,true,2,122,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 2 [(9,9,false,0,15,false)]) <|
  CertTree.branch 0 4 (CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.killDeg 5 9 51 false) .leaf) (CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.killDeg 12 9 21 false) .leaf)),
  ((266837,533587), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((266837,533603), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,91,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 2 [(9,9,false,2,90,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.killDeg 16 9 90 false) .leaf),
  ((266837,536603), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((266837,536615), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((266837,536619), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,122,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,124,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 12 9 28 false) .leaf)]
theorem done266837 : solved ⟨designs[26], ((Equiv.swap 16 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data266837.map Prod.fst) :=
  solved_of_valid (trees := data266837) (by decide +kernel)

def data274455 : Trees := [
  ((274455,22083), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((274455,22097), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((274455,22113), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,20,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,27,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,117,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.branch 1 4 (CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,94,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,69,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf) (CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf)),
  ((274455,29225), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,82,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 2 [(9,9,false,1,30,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 2 [(9,9,false,2,82,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.branch 0 12 (CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.killDeg 13 9 19 false) .leaf) (CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,1,117,false)]) <|
  CertTree.step (.killDeg 1 9 60 false) .leaf)),
  ((274455,528971), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((274455,528985), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((274455,528995), CertTree.step (.killDeg 5 9 83 false) .leaf),
  ((274455,528997), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((274455,529001), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,117,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,90,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.killDeg 5 9 19 false) .leaf),
  ((274455,529507), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,27,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 2 [(9,9,false,2,90,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,2,90,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.killDeg 5 9 26 false) .leaf)]
theorem done274455 : solved ⟨designs[26], ((Equiv.swap 16 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data274455.map Prod.fst) :=
  solved_of_valid (trees := data274455) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G20
