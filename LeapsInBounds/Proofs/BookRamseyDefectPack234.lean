module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data25131 : Trees := [
  ((25131,18148), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((25131,19681), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((25131,25797), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((25131,34529), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((25131,34532), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((25131,35553), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((25131,36065), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((25131,41669), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((25131,42085), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((25131,42092), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((25131,42149), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((25131,42179), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((25131,42181), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((25131,43203), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((25131,524999), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((25131,525415), CertTree.step (.killDeg 2 9 90 false) .leaf),
  ((25131,525421), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((25131,525479), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((25131,525511), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf)]
theorem done25131 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data25131.map Prod.fst) :=
  solved_of_valid (trees := data25131) (by decide +kernel)

def data25127 : Trees := [
  ((25127,19681), CertTree.step (.killDeg 14 9 115 false) .leaf),
  ((25127,34529), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,99,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((25127,34532), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((25127,35553), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((25127,36065), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,98,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((25127,42089), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,127,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((25127,42092), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((25127,42179), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((25127,42181), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((25127,43113), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((25127,43203), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((25127,525419), CertTree.step (.killDeg 4 9 85 false) .leaf),
  ((25127,525421), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((25127,525511), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((25127,526443), CertTree.step (.killDeg 4 9 91 false) .leaf)]
theorem done25127 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data25127.map Prod.fst) :=
  solved_of_valid (trees := data25127) (by decide +kernel)

def data25133 : Trees := [
  ((25133,18146), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((25133,19170), CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,115,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,29,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,81,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.killDeg 14 9 80 false) .leaf),
  ((25133,19681), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,2,115,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,2,88,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,20,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,0,82,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,25,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,2,24,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 13 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.branch 1 7 (CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,56,false)]) <|
  CertTree.step (.killDeg 7 9 81 false) .leaf) (CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,0,10,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.killDeg 5 9 10 false) .leaf)),
  ((25133,19682), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((25133,25795), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((25133,25798), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((25133,26819), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((25133,34529), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((25133,34530), CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((25133,34532), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((25133,35553), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,0,119,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.branch 13 15 (CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 17 false) .leaf) (CertTree.branch 4 10 (CertTree.branch 2 12 (CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 12 9 20 false) .leaf) (CertTree.branch 6 7 (CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,57,false)]) <|
  CertTree.branch 5 6 (CertTree.branch 0 13 (CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,54,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 12 9 20 false) .leaf) (CertTree.branch 0 14 (CertTree.branch 0 9 (CertTree.branch 9 10 (CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,20,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 2 [(9,9,false,2,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.killDeg 4 9 16 false) .leaf) (CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,20,false)]) <|
  CertTree.step (.killDeg 4 9 20 false) .leaf)) (CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.killDeg 4 9 20 false) .leaf)) (CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.killDeg 4 9 20 false) .leaf))) (CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,54,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,1,54,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 13 9 20 false) .leaf)) (CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,54,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,1,54,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 13 9 20 false) .leaf))) (CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,54,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 13 9 20 false) .leaf))),
  ((25133,35554), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 65 false) .leaf),
  ((25133,36065), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,122,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,0,119,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,2,88,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 2 [(9,9,false,2,57,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,0,82,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,84,false)]) <|
  CertTree.branch 2 8 (CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,4,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 3 9 80 false) .leaf) (CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.killDeg 15 9 52 false) .leaf)),
  ((25133,36066), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 97 false) .leaf),
  ((25133,41667), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((25133,41670), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((25133,42083), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((25133,42086), CertTree.step (.killDeg 2 9 83 false) .leaf),
  ((25133,42090), CertTree.step (.killDeg 3 9 115 false) .leaf),
  ((25133,42147), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((25133,42150), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((25133,42179), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((25133,42181), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((25133,42182), CertTree.step (.killDeg 2 9 99 false) .leaf),
  ((25133,43107), CertTree.step (.killDeg 11 9 91 false) .leaf),
  ((25133,43114), CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((25133,43171), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((25133,43203), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((25133,524999), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((25133,525415), CertTree.step (.killDeg 2 9 83 false) .leaf),
  ((25133,525419), CertTree.step (.killDeg 3 9 115 false) .leaf),
  ((25133,525422), CertTree.step (.killDeg 2 9 99 false) .leaf),
  ((25133,525479), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((25133,525511), CertTree.step (.killDeg 2 9 99 false) .leaf),
  ((25133,526443), CertTree.step (.killDeg 4 9 91 false) .leaf)]
theorem done25133 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data25133.map Prod.fst) :=
  solved_of_valid (trees := data25133) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
