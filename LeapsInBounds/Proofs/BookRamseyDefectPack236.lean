module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data524847 : Trees := [
  ((524847,18145), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((524847,18148), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((524847,19169), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,58,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 2 [(9,9,false,1,53,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 1 [(9,9,true,2,60,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,60,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,41,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 2 [(9,9,false,2,5,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.branch 0 4 (CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.killDeg 9 9 20 false) .leaf) (CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,1,60,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.killDeg 4 9 16 false) .leaf)),
  ((524847,19681), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 2 [(9,9,false,1,53,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,2,77,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,105,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 3 9 89 false) .leaf),
  ((524847,25283), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((524847,25285), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((524847,25699), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((524847,25701), CertTree.step (.killDeg 2 9 83 false) .leaf),
  ((524847,25705), CertTree.step (.killDeg 3 9 53 false) .leaf),
  ((524847,25708), CertTree.step (.killDeg 2 9 99 false) .leaf),
  ((524847,25763), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((524847,25765), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((524847,25795), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((524847,25797), CertTree.step (.killDeg 2 9 99 false) .leaf),
  ((524847,26723), CertTree.step (.killDeg 11 9 91 false) .leaf),
  ((524847,26729), CertTree.step (.killDeg 3 9 53 false) .leaf),
  ((524847,26787), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((524847,26819), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf)]
theorem done524847 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data524847.map Prod.fst) :=
  solved_of_valid (trees := data524847) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
