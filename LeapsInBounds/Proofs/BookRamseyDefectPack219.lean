module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data525003 : Trees := [
  ((525003,21317), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((525003,21324), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((525003,21701), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((525003,21827), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,0,82,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 2 [(9,9,false,1,32,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.branch 4 14 (CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,61,false)]) <|
  CertTree.step (.killDeg 14 9 5 false) .leaf) (CertTree.branch 4 15 (CertTree.branch 2 14 (CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,61,false)]) <|
  CertTree.step (.killDeg 14 9 5 false) .leaf) (CertTree.branch 4 16 (CertTree.branch 3 14 (CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.killDeg 3 9 10 false) .leaf) (CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.branch 13 14 (CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 14 9 16 false) .leaf) (CertTree.branch 2 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf) (CertTree.branch 3 8 (CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,56,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,72,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 3 9 24 false) .leaf) (CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,72,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 2 [(9,9,false,1,72,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,72,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.branch 0 3 (CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.killDeg 5 9 70 false) .leaf) (CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.killDeg 5 9 70 false) .leaf)))))) (CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,109,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,44,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 2 [(9,9,false,2,44,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.killDeg 8 9 45 false) .leaf))) (CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.killDeg 17 9 44 false) .leaf))),
  ((525003,21829), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.killDeg 10 9 89 false) .leaf),
  ((525003,28743), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((525003,28749), CertTree.step (.killDeg 3 9 83 false) .leaf),
  ((525003,28755), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((525003,28757), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((525003,28761), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((525003,28764), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((525003,28807), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((525003,28813), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((525003,28935), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((525003,28939), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((525003,28941), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((525003,264005), CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.killDeg 7 9 51 false) .leaf),
  ((525003,266837), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 21 false) .leaf),
  ((525003,266844), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((525003,267015), CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 85 false) .leaf),
  ((525003,267021), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((525003,267335), CertTree.step (.killDeg 10 9 91 false) .leaf),
  ((525003,267347), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((525003,267349), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((525003,267399), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((525003,267527), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((525003,274447), CertTree.step (.killDeg 3 9 83 false) .leaf),
  ((525003,274455), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 21 false) .leaf),
  ((525003,274459), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((525003,274461), CertTree.step (.killDeg 3 9 99 false) .leaf)]
theorem done525003 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data525003.map Prod.fst) :=
  solved_of_valid (trees := data525003) (by decide +kernel)

def data528527 : Trees := [
  ((528527,21315), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((528527,21321), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((528527,21827), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,58,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,46,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,71,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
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
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.branch 13 14 (CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 17 false) .leaf) (CertTree.branch 9 14 (CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,49,false)]) <|
  CertTree.step (.killDeg 14 9 5 false) .leaf) (CertTree.branch 6 17 (CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,56,false)]) <|
  CertTree.branch 4 15 (CertTree.branch 4 17 (CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,50,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 12 9 116 false) .leaf) (CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.branch 3 4 (CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,56,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,72,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 2 [(9,9,false,1,116,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.killDeg 5 9 36 false) .leaf) (CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 2 [(9,9,false,1,36,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,36,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.killDeg 12 9 38 false) .leaf))) (CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.killDeg 17 9 8 false) .leaf)) (CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,2,58,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,89,false)]) <|
  CertTree.step (.killDeg 12 9 48 false) .leaf)))),
  ((528527,25283), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((528527,25289), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((528527,25411), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((528527,25417), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((528527,25795), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((528527,25923), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,1,58,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,46,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.branch 12 14 (CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 14 9 17 false) .leaf) (CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,56,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.branch 4 15 (CertTree.branch 9 11 (CertTree.branch 3 4 (CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,1,56,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.killDeg 11 9 48 false) .leaf) (CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,2,72,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 2 9 89 false) .leaf)) (CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,44,false)]) <|
  CertTree.step (.killDeg 12 9 38 false) .leaf)) (CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.killDeg 17 9 104 false) .leaf))),
  ((528527,28755), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((528527,28761), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((528527,263875), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((528527,264003), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 10 9 27 false) .leaf),
  ((528527,266835), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 21 false) .leaf),
  ((528527,266841), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((528527,267347), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((528527,270919), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((528527,270923), CertTree.step (.killDeg 3 9 83 false) .leaf),
  ((528527,270931), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 21 false) .leaf),
  ((528527,270937), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((528527,271111), CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 85 false) .leaf),
  ((528527,271115), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((528527,271431), CertTree.step (.killDeg 10 9 91 false) .leaf),
  ((528527,271443), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((528527,271623), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf)]
theorem done528527 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data528527.map Prod.fst) :=
  solved_of_valid (trees := data528527) (by decide +kernel)

def data525511 : Trees := [
  ((525511,21193), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((525511,21315), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,21321), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,22851), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,28747), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,28755), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,28761), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,28811), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((525511,28935), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,28939), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,265027), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,266827), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,266835), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,266841), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,266891), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((525511,267015), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,267019), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,268371), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,268551), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,274447), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,274455), CertTree.step (.killDeg 10 9 59 false) .leaf),
  ((525511,274459), CertTree.step (.killDeg 10 9 59 false) .leaf)]
theorem done525511 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data525511.map Prod.fst) :=
  solved_of_valid (trees := data525511) (by decide +kernel)

def data266775 : Trees := [
  ((266775,21193), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((266775,21699), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((266775,25283), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((266775,25289), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((266775,25795), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((266775,28747), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((266775,28761), CertTree.step (.killDeg 4 9 51 false) .leaf),
  ((266775,28811), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((266775,528587), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((266775,532679), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((266775,532683), CertTree.step (.killDeg 4 9 53 false) .leaf)]
theorem done266775 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data266775.map Prod.fst) :=
  solved_of_valid (trees := data266775) (by decide +kernel)

def data266767 : Trees := [
  ((266767,21699), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((266767,25283), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((266767,25289), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((266767,25795), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((266767,28755), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((266767,28761), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((266767,271443), CertTree.step (.killDeg 16 9 115 false) .leaf),
  ((266767,532679), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((266767,532683), CertTree.step (.killDeg 3 9 51 false) .leaf)]
theorem done266767 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data266767.map Prod.fst) :=
  solved_of_valid (trees := data266767) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
