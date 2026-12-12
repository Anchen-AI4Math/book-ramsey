module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data18083 : Trees := [
  ((18083,25196), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,25413), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,26729), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,26947), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,34660), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,35681), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,41573), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,41577), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,41580), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,41669), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,41765), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,41795), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,41797), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,43107), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,43113), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,43203), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,43299), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,43331), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,524909), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,525127), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((18083,526443), CertTree.step (.killDeg 4 9 91 false) .leaf),
  ((18083,532527), CertTree.step (.killDeg 4 9 92 false) .leaf),
  ((18083,532559), CertTree.step (.killDeg 4 9 92 false) .leaf)]
theorem done18083 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data18083.map Prod.fst) :=
  solved_of_valid (trees := data18083) (by decide +kernel)

def data18085 : Trees := [
  ((18085,19298), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.killDeg 7 9 23 false) .leaf),
  ((18085,25194), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((18085,25411), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((18085,25414), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((18085,26723), CertTree.step (.killDeg 11 9 91 false) .leaf),
  ((18085,26729), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((18085,26730), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((18085,26819), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18085,26915), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((18085,26947), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((18085,34658), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.killDeg 7 9 23 false) .leaf),
  ((18085,35554), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18085,35681), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,2,39,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,28,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,2,39,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 7 15 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.branch 8 13 (CertTree.branch 2 13 (CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,0,16,false)]) <|
  CertTree.step (.killDeg 2 9 50 false) .leaf) (CertTree.branch 2 12 (CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,50,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,70,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 2 9 48 false) .leaf) (CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.branch 1 2 (CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,114,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,34,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,2,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 12 9 16 false) .leaf) (CertTree.branch 3 4 (CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.branch 1 12 (CertTree.step (.pairStep 3 12 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,89,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,20,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 10 9 20 false) .leaf) (CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,2,20,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,20,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,2,20,false)]) <|
  CertTree.step (.killDeg 4 9 20 false) .leaf)) (CertTree.step (.pairStep 0 3 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,1,80,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 2 [(9,9,false,2,52,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.killDeg 17 9 61 false) .leaf))))) (CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 16 false) .leaf)),
  ((18085,35682), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.killDeg 7 9 23 false) .leaf),
  ((18085,41571), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((18085,41574), CertTree.step (.killDeg 2 9 83 false) .leaf),
  ((18085,41577), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((18085,41578), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,39,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.killDeg 7 9 23 false) .leaf),
  ((18085,41580), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((18085,41667), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18085,41670), CertTree.step (.killDeg 2 9 99 false) .leaf),
  ((18085,41763), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((18085,41766), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((18085,41795), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((18085,41797), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((18085,41798), CertTree.step (.killDeg 2 9 99 false) .leaf),
  ((18085,43107), CertTree.step (.killDeg 11 9 91 false) .leaf),
  ((18085,43113), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((18085,43114), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.killDeg 7 9 23 false) .leaf),
  ((18085,43171), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18085,43203), CertTree.step (.killDeg 7 9 55 false) .leaf),
  ((18085,43299), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((18085,43331), CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 11 9 29 false) .leaf),
  ((18085,524907), CertTree.step (.killDeg 4 9 85 false) .leaf),
  ((18085,524910), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((18085,525127), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((18085,526443), CertTree.step (.killDeg 4 9 91 false) .leaf),
  ((18085,532527), CertTree.step (.killDeg 2 9 113 false) .leaf),
  ((18085,532559), CertTree.step (.killDeg 2 9 99 false) .leaf)]
theorem done18085 : solved ⟨designs[29], ((Equiv.swap 4 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data18085.map Prod.fst) :=
  solved_of_valid (trees := data18085) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G23
