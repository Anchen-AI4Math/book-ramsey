module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data18019 : Trees := [
  ((18019,41580), CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 2 [(9,9,false,1,44,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,19,false)]) <|
  CertTree.step (.killDeg 17 9 53 false) .leaf),
  ((18019,41637), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,0,97,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,0,119,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 2 [(9,9,false,2,33,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.branch 3 4 (CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 2 [(9,9,false,1,35,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 5 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.killDeg 0 9 26 false) .leaf) (CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.killDeg 14 9 49 false) .leaf)),
  ((18019,43113), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((18019,43171), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((18019,532527), CertTree.step (.killDeg 4 9 92 false) .leaf)]
theorem done18019 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data18019.map Prod.fst) :=
  solved_of_valid (trees := data18019) (by decide +kernel)

def data18025 : Trees := [
  ((18025,25254), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((18025,26787), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((18025,35554), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((18025,41574), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((18025,41635), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((18025,41637), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((18025,41638), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((18025,43107), CertTree.step (.killDeg 11 9 91 false) .leaf),
  ((18025,43114), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((18025,43171), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 21 false) .leaf),
  ((18025,524967), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((18025,532527), CertTree.step (.killDeg 3 9 51 false) .leaf)]
theorem done18025 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data18025.map Prod.fst) :=
  solved_of_valid (trees := data18025) (by decide +kernel)

def data18021 : Trees := [
  ((18021,26730), CertTree.step (.killDeg 14 9 115 false) .leaf),
  ((18021,26787), CertTree.step (.killDeg 14 9 115 false) .leaf),
  ((18021,35554), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((18021,41578), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,99,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,99,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((18021,41635), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,99,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((18021,41638), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((18021,43107), CertTree.step (.killDeg 11 9 91 false) .leaf),
  ((18021,43113), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((18021,43114), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,98,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,98,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((18021,43171), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,98,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((18021,526443), CertTree.step (.killDeg 4 9 91 false) .leaf),
  ((18021,532527), CertTree.step (.killDeg 2 9 51 false) .leaf)]
theorem done18021 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data18021.map Prod.fst) :=
  solved_of_valid (trees := data18021) (by decide +kernel)

def data18028 : Trees := [
  ((18028,25251), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((18028,26723), CertTree.step (.killDeg 11 9 91 false) .leaf),
  ((18028,26787), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((18028,35553), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.branch 7 13 (CertTree.branch 3 13 (CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 15 9 5 false) .leaf) (CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 2 [(9,9,false,1,64,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.branch 2 7 (CertTree.branch 7 12 (CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,32,false)]) <|
  CertTree.step (.killDeg 7 9 80 false) .leaf) (CertTree.branch 2 13 (CertTree.step (.pairStep 0 2 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,48,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,1,48,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.branch 2 5 (CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,16,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 12 9 16 false) .leaf) (CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 12 9 16 false) .leaf)) (CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.killDeg 9 9 20 false) .leaf))) (CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 2 [(9,9,false,1,33,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.killDeg 17 9 44 false) .leaf))) (CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 0 true) .leaf)),
  ((18028,41571), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((18028,41635), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((18028,41637), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((18028,43107), CertTree.step (.killDeg 11 9 91 false) .leaf),
  ((18028,43113), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((18028,43171), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((18028,524967), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((18028,526443), CertTree.step (.killDeg 4 9 91 false) .leaf),
  ((18028,532527), CertTree.step (.killDeg 2 9 99 false) .leaf)]
theorem done18028 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data18028.map Prod.fst) :=
  solved_of_valid (trees := data18028) (by decide +kernel)

def data19043 : Trees := [
  ((19043,25708), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,25765), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,34532), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,38113), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,41580), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,41637), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,42085), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,42089), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,42092), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,42147), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,42149), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,45161), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,45219), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,525421), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,525479), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((19043,532527), CertTree.step (.killDeg 4 9 92 false) .leaf)]
theorem done19043 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data19043.map Prod.fst) :=
  solved_of_valid (trees := data19043) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
