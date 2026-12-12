module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data528471 : Trees := [
  ((528471,21193), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((528471,25283), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((528471,25289), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,21,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,113,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 3 9 24 false) .leaf),
  ((528471,25795), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((528471,28811), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,21,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 3 9 24 false) .leaf),
  ((528471,263875), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((528471,266891), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,21,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 3 9 24 false) .leaf),
  ((528471,270923), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,21,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 3 9 24 false) .leaf),
  ((528471,270937), CertTree.step (.killDeg 4 9 51 false) .leaf),
  ((528471,270983), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.killDeg 2 9 21 false) .leaf),
  ((528471,270987), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,21,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 3 9 24 false) .leaf),
  ((528471,271495), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf)]
theorem done528471 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data528471.map Prod.fst) :=
  solved_of_valid (trees := data528471) (by decide +kernel)

def data528463 : Trees := [
  ((528463,25283), CertTree.step (.killDeg 3 9 58 false) .leaf),
  ((528463,25289), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((528463,25795), CertTree.step (.killDeg 3 9 58 false) .leaf),
  ((528463,263875), CertTree.step (.killDeg 3 9 58 false) .leaf),
  ((528463,270931), CertTree.step (.killDeg 3 9 58 false) .leaf),
  ((528463,270937), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((528463,270983), CertTree.step (.killDeg 3 9 58 false) .leaf),
  ((528463,270987), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((528463,271443), CertTree.step (.killDeg 3 9 58 false) .leaf),
  ((528463,271495), CertTree.step (.killDeg 3 9 58 false) .leaf)]
theorem done528463 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data528463.map Prod.fst) :=
  solved_of_valid (trees := data528463) (by decide +kernel)

def data528475 : Trees := [
  ((528475,21189), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((528475,21196), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((528475,21701), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,63,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,71,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.branch 3 11 (CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.killDeg 11 9 22 false) .leaf) (CertTree.branch 9 14 (CertTree.step (.pairStep 5 14 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,49,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 14 9 24 false) .leaf) (CertTree.branch 4 13 (CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 5 false) .leaf) (CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.branch 4 14 (CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 4 false) .leaf) (CertTree.branch 13 14 (CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,17,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 6 9 88 false) .leaf) (CertTree.branch 1 14 (CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 6 9 88 false) .leaf) (CertTree.branch 6 14 (CertTree.branch 0 17 (CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,86,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,2,88,false)]) <|
  CertTree.step (.killDeg 5 9 16 false) .leaf) (CertTree.branch 12 17 (CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.branch 12 15 (CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,68,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,68,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.killDeg 5 9 84 false) .leaf) (CertTree.branch 0 8 (CertTree.branch 3 7 (CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,56,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,0,70,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.branch 0 3 (CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,68,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.killDeg 5 9 84 false) .leaf) (CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,68,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,2,108,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,120,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,74,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 2 [(9,9,false,1,120,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 1 9 108 false) .leaf)) (CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,4,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.killDeg 17 9 16 false) .leaf)) (CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,5,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,1,4,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,5,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,5,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,2,75,false)]) <|
  CertTree.step (.killDeg 15 9 102 false) .leaf))) (CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,1,120,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.killDeg 5 9 84 false) .leaf))) (CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 6 9 88 false) .leaf)))))))),
  ((528475,25283), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((528475,25285), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((528475,25289), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((528475,25292), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((528475,25795), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,0,119,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.branch 12 14 (CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 14 9 17 false) .leaf) (CertTree.branch 2 14 (CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.killDeg 14 9 5 false) .leaf) (CertTree.branch 9 13 (CertTree.branch 3 11 (CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.killDeg 11 9 22 false) .leaf) (CertTree.branch 6 13 (CertTree.branch 2 4 (CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,118,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,1,36,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,41,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.killDeg 17 9 104 false) .leaf) (CertTree.branch 9 14 (CertTree.step (.pairStep 5 14 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,49,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 14 9 16 false) .leaf) (CertTree.branch 4 9 (CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,118,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 2 [(9,9,false,1,36,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,41,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.killDeg 17 9 104 false) .leaf) (CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.branch 2 12 (CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.killDeg 12 9 22 false) .leaf) (CertTree.branch 2 13 (CertTree.branch 2 5 (CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,2,120,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.killDeg 0 9 55 false) .leaf) (CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,1,55,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,1,55,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.killDeg 6 9 80 false) .leaf)) (CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.killDeg 11 9 22 false) .leaf)))))) (CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,78,false)]) <|
  CertTree.step (.killDeg 6 9 88 false) .leaf))) (CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.killDeg 5 9 48 false) .leaf)))),
  ((528475,25797), CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,0,119,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,84,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.branch 3 7 (CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,56,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 5 false) .leaf) (CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 5 false) .leaf)),
  ((528475,28807), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((528475,28813), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((528475,263875), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 10 9 27 false) .leaf),
  ((528475,263877), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 10 9 27 false) .leaf),
  ((528475,266887), CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 85 false) .leaf),
  ((528475,266893), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((528475,267399), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((528475,270919), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((528475,270925), CertTree.step (.killDeg 3 9 83 false) .leaf),
  ((528475,270933), CertTree.step (.killDeg 4 9 115 false) .leaf),
  ((528475,270940), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((528475,270983), CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 85 false) .leaf),
  ((528475,270987), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((528475,270989), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((528475,271431), CertTree.step (.killDeg 10 9 91 false) .leaf),
  ((528475,271445), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((528475,271495), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf)]
theorem done528475 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data528475.map Prod.fst) :=
  solved_of_valid (trees := data528475) (by decide +kernel)

def data524999 : Trees := [
  ((524999,21321), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,21827), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,28747), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,28755), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,28761), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,28811), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,28935), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,28939), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,266841), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,267019), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,267347), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,267527), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,274447), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,274455), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((524999,274459), CertTree.step (.killDeg 7 9 39 false) .leaf)]
theorem done524999 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data524999.map Prod.fst) :=
  solved_of_valid (trees := data524999) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
